import json
from pathlib import Path
import random
import sys
import unittest
from fractions import Fraction as F

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import mpmath as mp
from clifford_reconstruction.arithmetic import CI, RI, QC, pi_interval, sincos_pi
from clifford_reconstruction.clifford import Pauli, Word, Quadratic, solve_affine, pauli_rotation_clifford
from clifford_reconstruction.evaluator import (Circuit, Rotation, JetResult, certify_bandwidth, cosine_family,
                       perturbed_family, evaluate_jet, greedy_blocks, relative_fold)
from clifford_reconstruction.reconstruction import reconstruct, reconstruct_circuit, verify_weights
from dense_oracle import (number, pauli_matrix, word_matrix, expectation,
                          exact_amplitude_number)

mp.mp.dps = 90


class ArithmeticTests(unittest.TestCase):
    def test_pi_and_trigonometric_enclosures(self):
        for precision in (32, 64, 100):
            interval = pi_interval(precision)
            self.assertLessEqual(number(interval.lo), mp.pi)
            self.assertGreaterEqual(number(interval.hi), mp.pi)
            for a in (F(-23, 17), F(1, 7), F(10001, 19), F(3, 2), F(0)):
                sine, cosine = sincos_pi(a, precision)
                for z, truth in ((sine, mp.sin(mp.pi * number(a))),
                                 (cosine, mp.cos(mp.pi * number(a)))):
                    # Exact zeros have an independent numerical oracle residual.
                    self.assertLessEqual(number(z.lo) - mp.mpf("1e-85"), truth)
                    self.assertGreaterEqual(number(z.hi) + mp.mpf("1e-85"), truth)

    def test_exact_quadratic_sums_and_affine_constraints(self):
        rng = random.Random(812)
        for n in range(8):
            for _ in range(30):
                q = Quadratic()
                q.c = rng.randrange(4)
                for j in range(n):
                    q.linear(j, rng.randrange(4))
                for j in range(n):
                    for k in range(j):
                        if rng.randrange(2):
                            q.edge(j, k)
                expected = sum((1j)**((q.c + sum(a * ((x >> j) & 1) for j, a in q.a.items())
                                      + 2 * sum(((x >> j) & 1) * ((x >> k) & 1) for j, k in q.b)) % 4)
                               for x in range(1 << n))
                actual = exact_amplitude_number(q.sum_exact())
                self.assertLess(abs(actual - expected), mp.mpf("1e-80"))
                equations = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(6)]
                expected_set = {x for x in range(1 << n)
                                if all((a & x).bit_count() % 2 == b for a, b in equations)}
                affine = solve_affine(n, equations)
                if affine is None:
                    self.assertFalse(expected_set)
                else:
                    dim = max((a.bit_length() for a, _ in affine), default=0)
                    actual_set = {sum((((a & x).bit_count() % 2) ^ b) << j
                                      for j, (a, b) in enumerate(affine)) for x in range(1 << dim)}
                    self.assertEqual(actual_set, expected_set)


class CliffordTests(unittest.TestCase):
    def test_random_words_amplitudes_and_conjugation(self):
        rng = random.Random(332)
        for n in (1, 2, 3):
            for _ in range(12):
                gates = []
                for __ in range(8):
                    if n > 1 and rng.randrange(3) == 0:
                        a, b = rng.sample(range(n), 2)
                        gates.append((rng.choice(("CX", "CZ", "SWAP")), a, b))
                    else:
                        gates.append((rng.choice(("H", "S", "SDG", "X", "Z")), rng.randrange(n)))
                word = Word(n, tuple(gates), rng.randrange(8))
                dense = word_matrix(word)
                initial = rng.randrange(1 << n)
                for output in range(1 << n):
                    actual = exact_amplitude_number(word.amplitude(output, initial))
                    self.assertLess(abs(actual - dense[output, initial]), mp.mpf("1e-80"))
                p = Pauli(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.randrange(2))
                actual = pauli_matrix(word.conjugate(p))
                expected = dense * pauli_matrix(p) * dense.transpose_conj()
                self.assertLess(mp.norm(actual - expected), mp.mpf("1e-80"))

    def test_pauli_rotation_global_phase(self):
        rng = random.Random(455)
        for n in (1, 2, 3):
            for _ in range(16):
                p = Pauli(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.randrange(2))
                k = rng.randrange(-12, 13)
                actual = word_matrix(pauli_rotation_clifford(p, k))
                angle = mp.pi * k / 4
                expected = mp.cos(angle) * mp.eye(1 << n) - mp.j * mp.sin(angle) * pauli_matrix(p)
                self.assertLess(mp.norm(actual - expected), mp.mpf("1e-79"))
        for phase in range(8):
            word = Word(1, (("S", 0),), phase)
            a = exact_amplitude_number(word.amplitude(1, 1))
            self.assertLess(abs(a - mp.j * mp.exp(mp.j * mp.pi * phase / 4)), mp.mpf("1e-80"))

    def test_relative_fold_general_clifford(self):
        n = 2
        # This O is not Hermitian; each branch must still retain its phase.
        observable = Word(n, (("S", 0), ("CX", 0, 1)), 3)
        block = (Rotation(Pauli(n, 0, 1), F(1, 7), 2),
                 Rotation(Pauli(n, 0, 2), F(2, 9), -1))
        residual = relative_fold(block, observable)
        self.assertIsNotNone(residual)
        theta = mp.mpf("0.231")
        def product(rotations):
            out = mp.eye(1 << n)
            for g in rotations:
                a = mp.pi * number(g.alpha_pi) + g.frequency * theta
                out = (mp.cos(a) * mp.eye(1 << n) - mp.j * mp.sin(a) * pauli_matrix(g.pauli)) * out
            return out
        v, o = product(block), word_matrix(observable)
        self.assertLess(mp.norm(v.transpose_conj() * o * v - product(residual) * o), mp.mpf("1e-80"))


class JetTests(unittest.TestCase):
    def test_jets_against_high_precision_dense_derivatives(self):
        rng = random.Random(198)
        for n in (1, 2):
            for _ in range(5):
                rotations = [Rotation(Pauli(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.randrange(2)),
                                      F(rng.randrange(-6, 7), rng.choice((7, 8, 9))), rng.randrange(-2, 3))
                             for __ in range(3)]
                circuit = Circuit(n, greedy_blocks(rotations),
                                  Pauli(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.randrange(2)),
                                  preparation=Word(n, (("H", 0), ("S", 0))),
                                  final=Word(n, (("H", n - 1),), 3))
                anchor, degree = F(2, 11), max(1, circuit.raw_degree)
                result = evaluate_jet(circuit, anchor, 2, 6, degree, F(1, 1 << 28))
                self.assertTrue(result.ok, result.reason)
                theta = mp.pi * number(anchor)
                for q, interval in enumerate(result.intervals):
                    truth = mp.diff(lambda t: expectation(circuit, t), theta, q) / degree**q
                    self.assertLessEqual(number(interval.lo) - mp.mpf("1e-78"), truth)
                    self.assertGreaterEqual(number(interval.hi) + mp.mpf("1e-78"), truth)
                    self.assertLessEqual(interval.radius, F(1, 1 << 28))

    def test_caps_are_sound_erasures(self):
        c = Circuit(1, ((Rotation(Pauli(1, 0, 1), F(1, 7), 1),),),
                    Pauli(1, 1), preparation=Word(1, (("H", 0),)))
        failed = evaluate_jet(c, order=2, cap=0, degree=2)
        self.assertFalse(failed.ok)
        self.assertIn("defect", failed.reason)
        self.assertEqual(failed.intervals, ())
        self.assertTrue(evaluate_jet(c, order=2, cap=1, degree=2).ok)
        failed = evaluate_jet(c, order=2, cap=1, degree=2, max_terms=2)
        self.assertFalse(failed.ok)
        self.assertIn("term-work", failed.reason)
        self.assertFalse(evaluate_jet(c, cap=1, eta=F(1, 1 << 200), max_bits=32).ok)

    def test_bandwidth_is_syntactic_and_large_qubit_family(self):
        for pairs in (1, 3, 16, 32):
            c = cosine_family(pairs)
            certificate = certify_bandwidth(c)
            self.assertEqual(certificate.degree, 2)
            self.assertEqual(certificate.raw_degree, 4 * pairs + 2)
            result = evaluate_jet(c, F(1, 13), 1, 1, 2)
            self.assertTrue(result.ok, result.reason)
            truth = mp.cos(2 * (mp.pi / 8 + mp.pi / 13))
            self.assertLessEqual(number(result.intervals[0].lo), truth)
            self.assertGreaterEqual(number(result.intervals[0].hi), truth)
            self.assertLessEqual(result.stats["max_live_terms"], 4)

    def test_nonzero_relative_residual_family(self):
        for pairs, perturbed in ((1, 1), (3, 2), (16, 1)):
            basis = sum(1 << (2 + 2*j) for j in range(perturbed))
            circuit = perturbed_family(pairs, {j: F(1, 7) for j in range(perturbed)}, basis)
            self.assertEqual(certify_bandwidth(circuit).degree, 2)
            result = evaluate_jet(circuit, F(1, 13), 1, 2*perturbed+1, 2)
            self.assertTrue(result.ok, result.reason)
            truth = mp.cos(2*mp.pi/7)**perturbed * mp.cos(2*(mp.pi/8 + mp.pi/13))
            self.assertLessEqual(number(result.intervals[0].lo), truth)
            self.assertGreaterEqual(number(result.intervals[0].hi), truth)
            self.assertFalse(evaluate_jet(circuit, F(1, 13), 0, 0, 2).ok)


class ReconstructionTests(unittest.TestCase):
    def test_full_pipeline_and_independent_weight_verification(self):
        for order, nodes in ((0, 5), (1, 3), (2, 2)):
            c = cosine_family(2)
            result, jets = reconstruct_circuit(c, nodes=nodes, order=order, cap=1)
            self.assertEqual(result.status, "ok", result.reason)
            truth = 1 / mp.sqrt(2)
            self.assertLessEqual(number(result.interval.lo), truth)
            self.assertGreaterEqual(number(result.interval.hi), truth)
            self.assertEqual(result.sign, 1)
            cert = json.loads(json.dumps(result.certificate))
            weights = [QC(F(a), F(b)) for a, b in cert["weights"]]
            interval, residual, _ = verify_weights(2, jets, order, cert["rows"], weights,
                                                    cert["arithmetic_bits"])
            self.assertEqual(interval, result.interval)
            self.assertEqual(str(residual), cert["residual_bound"])
            jets[0].normalization_degree = 3
            with self.assertRaises(ValueError):
                verify_weights(2, jets, order, cert["rows"], weights, cert["arithmetic_bits"])

    def test_erased_nodes_and_bad_coverage(self):
        c = cosine_family(0)
        jets = [evaluate_jet(c, F(2*j+1, 20), 0, 1, 2) for j in range(20)]
        for j in (2, 9):
            jets[j] = JetResult("erasure", F(2*j+1, 20), 0, 2, reason="test erasure")
        result = reconstruct(2, jets)
        self.assertEqual(result.status, "ok", result.reason)
        self.assertEqual(result.sign, 1)
        jets[12] = JetResult("erasure", F(25, 20), 0, 2)
        self.assertEqual(reconstruct(2, jets).status, "erasure")

    def test_constant_and_unresolved_data(self):
        c = Circuit(1, (), Pauli(1, 0, 1), basis=1)
        result, jets = reconstruct_circuit(c)
        self.assertEqual(result.status, "ok")
        self.assertEqual(result.sign, -1)
        self.assertEqual(result.degree, 0)
        broad = [JetResult("ok", F(2*j+1, 5), 0, 2, (RI.enclose(-1, 1),)) for j in range(5)]
        result = reconstruct(2, broad)
        self.assertEqual(result.status, "ok")
        self.assertIsNone(result.sign)
        self.assertEqual((result.interval.lo, result.interval.hi), (F(-1), F(1)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
