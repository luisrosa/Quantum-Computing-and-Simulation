"""Regression checks for exact arithmetic and matched-cap signed readout."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))
from clifford_reconstruction import (Circuit, JetResult, Pauli, QC, RI, Rotation,
    certify_bandwidth, cosine_family, decode_rational, evaluate_jet,
    aliased_ghz, reconstruct, reconstruct_circuit, verify_weights)


class CertificateTests(unittest.TestCase):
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
        # The original first-order example recomputes one node at higher
        # precision. A final-attempt count alone would report 10 instead of 14.
        tol = F(1, 2**24)
        _, original = reconstruct_circuit(cosine_family(1), cap=1, order=1, eta=tol, zeta=tol)
        self.assertEqual(sum(j.stats["total_amplitude_evaluations"] for j in original), 14)
        self.assertEqual(sum(j.stats["amplitude_evaluations"] for j in original), 10)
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
