"""Regression checks for exact arithmetic and matched-cap signed readout."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))
from clifford_reconstruction import (Circuit, JetResult, Pauli, QC, RI, Rotation,
    certify_bandwidth, cosine_family, decode_metadata, decode_rational, evaluate_jet,
    aliased_ghz, reconstruct, reconstruct_circuit, verify_weights)
from clifford_reconstruction.arithmetic import sincos_pi
from clifford_reconstruction.evaluator import _evaluate_once


class CertificateTests(unittest.TestCase):
    def test_range_reduction_tracks_requested_precision(self):
        for bits in (40, 192):
            for j in range(-33, 34):
                angle = F(j, 17)
                s, c = sincos_pi(angle, bits)
                self.assertEqual(sincos_pi(angle + F(1, 2), bits), (c, -s))
                self.assertLess(max(s.radius, c.radius), F(16, 2**bits))
                self.assertTrue((s * s + c * c).contains(1))

    def test_unbounded_metadata_round_trip(self):
        z, scale = Pauli(1, 0, 1), 1 << 15000
        circuit = Circuit(1, ((Rotation(z, 0, scale),),), z)
        result, _ = reconstruct_circuit(circuit)
        self.assertEqual(result.interval.lo, 1)
        self.assertEqual(result.interval.hi, 1)
        decoded = decode_metadata(json.loads(json.dumps(result.as_dict())))
        self.assertEqual(decoded["degree"], 0)
        self.assertEqual(decoded["certificate"]["bandwidth"]["raw_degree"], 2 * scale)
        self.assertIs(decoded["certificate"]["bandwidth"]["final_relative_bound"], False)
        for field in ("lo", "hi"):
            self.assertEqual(decode_rational(decoded["interval"][field]), 1)
        node = evaluate_jet(circuit, degree=scale)
        fields = decode_metadata(json.loads(json.dumps(node.as_dict())))
        self.assertEqual(fields["normalization_degree"], scale)
        self.assertEqual(decode_rational(fields["intervals"][0]["lo"]), 1)
        failed = reconstruct(scale, [node])
        self.assertEqual(failed.status, "erasure")
        self.assertEqual(decode_metadata(json.loads(json.dumps(failed.as_dict())))["degree"], scale)

    def test_strict_term_budget_and_partial_frontier(self):
        x, z = Pauli(1, 1), Pauli(1, 0, 1)
        circuit = Circuit(1, ((Rotation(z, F(1, 16), 1),),), x)
        for budget in range(6):
            trial = evaluate_jet(circuit, order=1, cap=1, max_terms=budget)
            self.assertEqual(trial.ok, budget == 5)
            self.assertEqual(trial.stats["total_created_terms"], budget)
            self.assertEqual(trial.stats["max_live_terms"], max(int(budget > 0), budget - 1))
        failed = evaluate_jet(circuit, cap=1, max_terms=2)
        self.assertFalse(failed.ok)
        self.assertEqual(failed.stats["total_created_terms"], 2)
        self.assertEqual(failed.stats["max_live_terms"], 1)
        with self.assertRaises(ValueError):
            evaluate_jet(circuit, cap=1, max_terms=1.5)

    def test_single_residual_attempt_on_withheld_nodes(self):
        for circuit, keep, order, polarity in (
                (aliased_ghz(1), [0, 1, 3, 4, 6, 8, 9, 11, 15], 1, 1),
                (aliased_ghz(-1), [0, 1, 3, 4, 6, 8, 9, 11, 15], 1, -1),
                (cosine_family(1, phase_pi=F(1, 16)), [3, 4, 5, 6, 7], 0, 1)):
            degree = certify_bandwidth(circuit).degree
            jets = [evaluate_jet(circuit, F(2*j+1, 16), order, 0, degree, F(1, 2**52))
                    if j in keep else JetResult("erasure", F(2*j+1, 16), order, degree)
                    for j in range(16)]
            self.assertEqual(reconstruct(degree, jets, order).status, "erasure")
            result = reconstruct(degree, jets, order, residual_bits=192, zeta=F(1, 2**80))
            self.assertEqual(result.sign, polarity)
            self.assertLess(result.interval.radius, F(1, 10**20))
            self.assertEqual(result.erasures, 16 - len(keep))
            cert = json.loads(json.dumps(result.as_dict()))["certificate"]
            self.assertEqual(cert["regime"], "verified_residual")
            self.assertEqual(cert["attempted_bits"], [192])
            weights = [QC(decode_rational(a), decode_rational(b)) for a, b in cert["weights"]]
            interval, residual, norm = verify_weights(degree, jets, order, cert["rows"], weights, 192)
            self.assertEqual(interval, result.interval)
            self.assertEqual(residual, decode_rational(cert["residual_bound"]))
            self.assertEqual(norm, decode_rational(cert["data_error_multiplier"]))
            root = interval if polarity > 0 else -interval
            if order == 1:
                self.assertTrue(root.lo**2 <= F(1, 2) <= root.hi**2)
            else:
                # cos(pi/8)^2 = (2+sqrt(2))/4. Multiplier exceeds the stable-grid bound.
                self.assertTrue(0 < 4 * root.lo**2 - 2)
                self.assertTrue((4 * root.lo**2 - 2)**2 <= 2 <= (4 * root.hi**2 - 2)**2)
                self.assertGreater(norm, 200)
                # A tiny residual alone says nothing about the sign.
                wide = [JetResult("ok", j.anchor_pi, 0, degree, (RI(-1, 1),))
                        if j.ok else j for j in jets]
                uncertain = reconstruct(degree, wide, 0, residual_bits=192, zeta=F(1, 2**80))
                self.assertEqual(uncertain.status, "ok")
                self.assertIsNone(uncertain.sign)
                self.assertEqual(uncertain.interval.radius, 1)
            rejected = reconstruct(degree, jets, order, residual_bits=192, max_bits=160)
            self.assertEqual(rejected.certificate["attempted_bits"], [])
            failed = reconstruct(degree, jets, order, residual_bits=32, zeta=F(1, 2**100))
            self.assertEqual(failed.status, "erasure")
            self.assertEqual(failed.certificate["attempted_bits"], [32])
            j = keep[0]
            jets[j] = JetResult("erasure", F(2*j+1, 16), order, degree)
            short = reconstruct(degree, jets, order, residual_bits=192)
            self.assertEqual(short.status, "erasure")
            self.assertEqual(short.certificate["attempted_bits"], [])

    def test_integer_endpoints_preserve_exact_zero(self):
        # Ry(3 pi/8), Rx(theta), Ry(-pi/8) gives E(theta) = sin(theta)^2.
        X, Y, Z = Pauli(1, 1), Pauli(1, 1, 1), Pauli(1, 0, 1)
        circuit = Circuit(1, ((Rotation(Y, F(3, 8)),), (Rotation(X, 0, 1),),
                              (Rotation(Y, F(-1, 8)),)), Z)
        values = [F(1, 4), 1, F(1, 4)] * 2
        tol = F(1, 2**64)
        actual, jets = reconstruct_circuit(circuit, nodes=6, cap=6, eta=tol, zeta=tol)
        self.assertTrue(all(j.ok and j.intervals[0].contains(v) for j, v in zip(jets, values)))
        self.assertTrue(actual.interval.contains(0))
        self.assertIsNone(actual.sign)
        for make in (lambda x: RI(x, x), RI.enclose):
            exact = [JetResult("ok", F(2*j+1, 6), 0, 2, (make(v),))
                     for j, v in enumerate(values)]
            result = reconstruct(2, exact, zeta=tol)
            self.assertTrue(result.interval.contains(0))
            self.assertIsNone(result.sign)
            self.assertIsInstance(result.interval.lo, F)
            self.assertIsInstance(result.interval.hi, F)
        ones = [JetResult("ok", F(2*j+1, 7), 0, 1, (RI(1, 1),)) for j in range(7)]
        self.assertTrue(reconstruct(1, ones).interval.contains(1))
        self.assertTrue((RI(1, 1) / 3).contains(F(1, 3)))
        for make in (RI, RI.enclose):
            with self.assertRaises(TypeError):
                make(0.1, 0.1)

    def test_large_exact_certificate_replays(self):
        huge = F(2**16384 - 1, 2**16384)
        data = json.loads(json.dumps(RI(-huge, huge).as_dict()))
        self.assertEqual(decode_rational(data["lo"]), -huge)
        self.assertEqual(decode_rational(data["hi"]), huge)
        jets = [JetResult("ok" if j else "erasure", F(2*j+1, 7), 0, 1, (RI(0, 0),))
                for j in range(7)]
        result = reconstruct(1, jets, zeta=F(1, 2**800))
        self.assertEqual(result.status, "ok")
        cert = json.loads(json.dumps(result.as_dict()))["certificate"]
        self.assertTrue(any(v.startswith("qhex1:") for pair in cert["weights"] for v in pair))
        weights = [QC(decode_rational(a), decode_rational(b)) for a, b in cert["weights"]]
        interval, residual, _ = verify_weights(1, jets, 0, cert["rows"], weights,
                                               cert["arithmetic_bits"])
        self.assertEqual(interval, result.interval)
        self.assertEqual(decode_rational(cert["residual_bound"]), residual)
        self.assertTrue(interval.contains(0))

    def test_target_erasure_and_hermite_coverage(self):
        # Exact quadrant reduction resolves the first-order grid in one
        # precision pass. Force a wider first enclosure to test retry charging.
        tol = F(1, 2**24)
        _, original = reconstruct_circuit(cosine_family(1), cap=1, order=1, eta=tol, zeta=tol)
        self.assertEqual(sum(j.stats["total_amplitude_evaluations"] for j in original), 10)
        x, z = Pauli(1, 1), Pauli(1, 0, 1)
        sample = Circuit(1, ((Rotation(z, F(1, 16), 1),),), x)

        def widened_first_attempt(*args):
            run = _evaluate_once(*args)
            if run.ok and run.precision_bits < 80:
                run.intervals = (RI(-1, 1),)
            return run

        with patch("clifford_reconstruction.evaluator._evaluate_once", widened_first_attempt):
            for budget in (3, 4, 5, 6):
                run = evaluate_jet(sample, cap=1, eta=tol, max_terms=budget)
                self.assertEqual(run.ok, budget == 6)
                self.assertEqual(run.stats["total_created_terms"], budget)
                self.assertEqual(run.stats["max_live_terms"], 2)
                self.assertEqual(run.stats["precision_attempts"], 1 + int(budget > 3))
                self.assertEqual(run.stats["total_amplitude_evaluations"], 4 if run.ok else 2)
        for circuit, sign in ((cosine_family(1, phase_pi=F(1, 16)), 1),
                              (aliased_ghz(1), 1), (aliased_ghz(-1), -1)):
            degree = certify_bandwidth(circuit).degree
            for anchor in (0, 1):
                target = evaluate_jet(circuit, anchor, cap=0, degree=degree)
                self.assertFalse(target.ok)
                self.assertIn("defect", target.reason)
            result, jets = reconstruct_circuit(circuit, nodes=16, cap=0, order=1)
            self.assertEqual(result.sign, sign)
            self.assertTrue(all(j.ok and j.stats["max_defects"] == 0 for j in jets))
            if degree == 8:
                self.assertEqual(reconstruct(8, jets, order=0).status, "erasure")
                # Check containment of ±1/sqrt(2) without floating-point arithmetic.
                def contains_root(interval, polarity):
                    z = interval if polarity == 1 else -interval
                    self.assertTrue(z.lo > 0 and z.lo**2 <= F(1, 2) <= z.hi**2)
                contains_root(result.interval, sign)
                for j, node in enumerate(jets):
                    contains_root(node.intervals[0], (-1)**(j+1))
                    contains_root(node.intervals[1], sign * (-1)**(j+1))
            else:
                self.assertEqual(degree, 2)
                self.assertEqual(reconstruct(2, jets, order=0).sign, 1)
