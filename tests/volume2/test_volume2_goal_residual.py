import sys
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'code' / 'controlled_contraction'))
from controlled_hybrid import GSum
from controlled_goal_residual import (
    ScaledGaussian, basis_state, expectation_word, make_trajectories,
    certify_trajectories, verify_certificate, upper_sqrt, physical_pair,
    expand_residual_tree, ResidualCapExceeded, ResidualWorkExceeded,
)


def dense_update(vector, gate):
    out = list(vector)
    if gate[0] == 'H':
        bit = 1 << gate[1]
        for x in range(len(vector)):
            if not x & bit:
                out[x] = vector[x] + vector[x | bit]
                out[x | bit] = vector[x] - vector[x | bit]
    else:
        mask = sum(1 << i for i in gate[1:])
        for x in range(len(vector)):
            if x & mask == mask:
                out[x] = -vector[x]
    return tuple(out)


def dense_target(a, b, gates):
    vector = tuple(a.numerator.value(x) for x in range(1 << a.n))
    exponent = a.exponent + b.exponent
    for gate in gates:
        vector = dense_update(vector, gate)
        exponent += gate[0] == 'H'
    assert exponent % 2 == 0
    return sum((b.numerator.value(x) * vector[x] for x in range(len(vector))), F(0)) / (1 << (exponent // 2))


def weak_policy(a, b, word):
    def compress(state, direction, cut):
        hit = direction == 'forward' and cut == 1
        hit |= direction == 'backward' and cut == len(word) - 1
        return state.scaled(F(1, 2)) if hit else state
    return make_trajectories(a, b, word, compress)


class GoalResidualTests(unittest.TestCase):
    def test_dyadic_upper_square_root(self):
        for x in (F(0), F(1, 4), F(2), F(7, 13), F(1, 2**70), F(2**50, 3)):
            for bits in (0, 5, 37):
                upper = upper_sqrt(x, bits)
                self.assertGreaterEqual(upper * upper, x)
                if upper:
                    self.assertLess((upper - F(1, 1 << bits))**2, x)
        with self.assertRaises(ValueError):
            upper_sqrt(-1)

    def test_triangular_identity_against_independent_dense_evolution(self):
        rng = Random(7041)
        alphabet = [('H', 0), ('H', 1), ('H', 2), ('Z', 1), ('CZ', 0, 2), ('CCZ', 0, 1, 2)]
        for _ in range(7):
            word = expectation_word(3, [rng.choice(alphabet) for _ in range(5)], parity=3)
            a = b = basis_state(3, rng.randrange(8))
            def compress(state, direction, cut):
                terms = state.numerator.terms
                if len(terms) > 1 and cut % 2:
                    terms = terms[::2]
                factor = F(3, 4) if (cut + (direction == 'backward')) % 3 == 0 else F(1)
                return ScaledGaussian(GSum(3, terms).scaled(factor), state.exponent)
            fwd, back = make_trajectories(a, b, word, compress)
            cert = certify_trajectories(word, fwd, back)
            truth = dense_target(a, b, word)
            remainder = sum((child.weight * dense_target(child.initial, child.final, child.gates)
                             for child in cert.children()), F(0))
            self.assertEqual(truth, cert.center + remainder)
            self.assertLessEqual(abs(truth - cert.center), cert.radius)
            self.assertTrue(verify_certificate(cert))
            self.assertFalse(verify_certificate(replace(cert, center=cert.center + 1)))
            for child in cert.children():
                self.assertLessEqual(child.initial.norm_squared(), 1)
                self.assertLessEqual(child.final.norm_squared(), 1)
                self.assertLess(len(child.gates), len(word))
                h = child.initial.exponent + child.final.exponent + sum(g[0] == 'H' for g in child.gates)
                self.assertEqual(h, cert.total_exponent)

    def test_one_exact_trajectory_makes_correction_exact(self):
        word = expectation_word(3, [('H', 0), ('H', 1), ('H', 2), ('CCZ', 0, 1, 2), ('H', 0)])
        a = b = basis_state(3)
        fwd, back = make_trajectories(a, b, word,
            lambda state, direction, cut: state.scaled(F(1, 2)) if direction == 'forward' else state)
        cert = certify_trajectories(word, fwd, back)
        self.assertEqual(cert.radius, 0)
        self.assertEqual(cert.center, dense_target(a, b, word))

    def test_temporally_separated_defects(self):
        word = (('H', 0), ('Z', 0), ('H', 0))
        a = b = basis_state(1)
        def compress(state, direction, cut):
            if direction == 'forward' and cut == len(word) or direction == 'backward' and cut == 0:
                return state.scaled(F(1, 7))
            return state
        fwd, back = make_trajectories(a, b, word, compress)
        cert = certify_trajectories(word, fwd, back)
        self.assertTrue(any(cert.forward_squares))
        self.assertTrue(any(cert.backward_squares))
        self.assertEqual(cert.radius, 0)
        self.assertEqual(cert.center, dense_target(a, b, word))

    def test_recursive_frontier_bound_and_eventual_exactness(self):
        a = b = basis_state(1)
        word = (('Z', 0),) * 10
        for depth in range(5):
            result = expand_residual_tree(a, b, word, weak_policy, depth=depth, mass_cap=F(1, 3))
            self.assertLessEqual(result.radius, F(1, 4)**depth)
            self.assertLessEqual(abs(result.center - 1), result.radius)
            self.assertEqual(result.nodes, depth + 1)
        exact = expand_residual_tree(a, b, word, weak_policy, depth=5, mass_cap=F(1, 3))
        self.assertEqual((exact.center, exact.radius), (1, 0))

    def test_zero_policy_is_not_a_strict_reducer(self):
        a = b = basis_state(1)
        word = (('H', 0), ('Z', 0), ('H', 0))
        def zero_policy(a, b, word):
            return make_trajectories(a, b, word,
                lambda state, direction, cut: state.scaled(0))
        with self.assertRaises(ResidualCapExceeded) as caught:
            expand_residual_tree(a, b, word, zero_policy, depth=2, mass_cap=F(1, 2))
        self.assertTrue(verify_certificate(caught.exception.certificate))
        self.assertEqual(caught.exception.certificate.radius, 1)
        with self.assertRaises(ResidualWorkExceeded):
            expand_residual_tree(a, b, (('Z', 0),) * 10, weak_policy, depth=5,
                                 mass_cap=F(1, 3), max_nodes=2)

    def test_invalid_scales_and_boundaries_are_rejected(self):
        a = b = basis_state(1)
        with self.assertRaises(ValueError):
            make_trajectories(a, b, (('H', 0),),
                lambda state, direction, cut: ScaledGaussian(state.numerator, state.exponent + 1))
        fwd, back = make_trajectories(a, b, (('H', 0),))
        with self.assertRaises(ValueError):
            certify_trajectories((('H', 0),), fwd, back)
        with self.assertRaises(ValueError):
            expand_residual_tree(a.scaled(2), b, (), weak_policy, depth=0)
        with self.assertRaises(ValueError):
            expectation_word(2, (('CCZ', 0, 1, 1),))

    def test_large_implicit_boundary_and_zero_length(self):
        a = basis_state(80, 1 << 79)
        word = (('Z', 79),) * 8
        result = expand_residual_tree(a, a, word, weak_policy, depth=2, mass_cap=F(1, 3))
        self.assertEqual(result.center, F(15, 16))
        self.assertEqual(result.radius, F(1, 16))
        self.assertEqual(physical_pair(a, a), 1)
        exact = expand_residual_tree(a, a, (), weak_policy, depth=0)
        self.assertEqual((exact.center, exact.radius), (1, 0))


if __name__ == '__main__':
    unittest.main()
