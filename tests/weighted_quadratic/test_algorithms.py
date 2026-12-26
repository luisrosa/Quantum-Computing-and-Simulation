"""Independent exact oracles and structural tests for M2.

Run from the repository root with python3 -m unittest discover -s tests/weighted_quadratic -v
Whole-domain enumeration is intentionally confined to these small oracles.
"""
from pathlib import Path
import random
import sys
import unittest
from fractions import Fraction as F

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "weighted_quadratic"))

from algebra import *
from algorithms import *
from pauli import *


def brute_product(model):
    out = ZERO
    ps = ranges(model.blocks)
    for x in range(1 << model.phase.n):
        if any(parity(row & x) != b for row, b in zip(model.constraints, model.rhs)):
            continue
        value = IPOW[model.phase(x)]
        for block, positions in zip(model.blocks, ps):
            y = sum(((x >> p) & 1) << j for j, p in enumerate(positions))
            value *= block.table[y]
        out += value
    return model.scalar * out


def brute_weighted(model):
    out = ZERO
    for x in range(1 << model.phase.n):
        value = IPOW[model.phase(x)]
        for factor in model.factors:
            value *= factor.table[matvec(factor.rows, x) ^ factor.offset]
        out += value
    return model.scalar * out


def random_phase(rng, n):
    return Phase(n, rng.randrange(4), tuple(rng.randrange(4) for _ in range(n)),
                 tuple(sum(rng.randrange(2) << j for j in range(i + 1, n)) for i in range(n)))


def direct_pauli(axes, target, input_word):
    """Aggregate actual Pauli operators in backward order, no history formula."""
    terms = {(target.x, target.z): IPOW[target.exponent]}
    for P in reversed(axes):
        new = {}
        for (x, z), value in terms.items():
            if parity((P.x & z) ^ (P.z & x)) == 0:
                new[x, z] = new.get((x, z), ZERO) + value
            else:
                new[x, z] = new.get((x, z), ZERO) + LAMBDA * value
                key = (x ^ P.x, z ^ P.z)
                value2 = LAMBDA * value * IPOW[(1 + P.exponent + 2 * parity(P.z & x)) % 4]
                new[key] = new.get(key, ZERO) + value2
        terms = {key: val for key, val in new.items() if val}
    return sum(value * ((-1) ** parity(z & input_word)) for (x, z), value in terms.items() if x == 0)


class AlgebraTests(unittest.TestCase):
    def test_cyclotomic_exact_and_bounds(self):
        self.assertEqual(ZETA**4, -ONE)
        self.assertEqual(LAMBDA * LAMBDA, F(1, 2))
        rng = random.Random(1201)
        for _ in range(50):
            z = C8(tuple(F(rng.randrange(-4, 5), rng.randrange(1, 5)) for _ in range(4)))
            if z:
                self.assertEqual(z * z.inverse(), ONE)
            lo, hi = z.abs_bounds()
            self.assertTrue(z.abs_le(hi))
            if lo:
                self.assertTrue(z.inverse().abs_le(1 / lo))

    def test_binary_solver_and_inverse(self):
        rng = random.Random(1202)
        for n in range(8):
            for _ in range(12):
                rows = tuple(rng.randrange(1 << n) for _ in range(n + 2))
                rhs = tuple(rng.randrange(2) for _ in rows)
                exact = {x for x in range(1 << n) if all(parity(a & x) == b for a, b in zip(rows, rhs))}
                affine = solve(rows, rhs, n)
                actual = set() if affine is None else {affine.point(x) for x in range(1 << len(affine.basis))}
                self.assertEqual(actual, exact)
                B = row_basis(rows)
                if len(B) == n:
                    inv = inverse(B)
                    for j in range(n):
                        self.assertEqual(matvec(B, matvec(inv, 1 << j)), 1 << j)

    def test_gauss_and_affine_substitution(self):
        rng = random.Random(1203)
        for n in range(10):
            for _ in range(12):
                phase = random_phase(rng, n)
                expected = sum(IPOW[phase(x)] for x in range(1 << n))
                self.assertEqual(gauss_sum(phase), expected)
                columns = tuple(rng.randrange(1 << n) for _ in range(min(n, 4)))
                origin = rng.randrange(1 << n)
                sub = phase.restrict(origin, columns)
                for x in range(1 << len(columns)):
                    self.assertEqual(sub(x), phase(origin ^ xor_sum(columns[j] for j in bits(x))))


class ProductTests(unittest.TestCase):
    def test_random_exact_convolution(self):
        rng = random.Random(2201)
        values = [ZERO, ONE, -ONE, I, LAMBDA, C8(F(1, 3)), C8((1, 1, 0, -1))]
        for _ in range(70):
            dims = [rng.randrange(1, 3) for _ in range(rng.randrange(1, 5))]
            n = sum(dims)
            blocks = tuple(Block([rng.choice(values) for _ in range(1 << k)]) for k in dims)
            rows = tuple(rng.randrange(1 << n) for _ in range(rng.randrange(4)))
            rhs = tuple(rng.randrange(2) for _ in rows)
            model = ProductSum(random_phase(rng, n), blocks, rng.choice(values), rows, rhs)
            self.assertEqual(exact_product(model).value, brute_product(model))

    def test_completion_and_cut_certificate(self):
        rng = random.Random(2202)
        for _ in range(24):
            n = 12
            B = random_phase(rng, n).polar()
            ps = tuple((2 * j, 2 * j + 1) for j in range(6))
            pivot = greedy_minor(B, ps)
            rem, L = symmetric_completion(B, ps, pivot)
            self.assertLessEqual(rank(L), 2 * pivot.r)
            for i, a in enumerate(rem):
                for j, b in enumerate(rem):
                    if a // 2 != b // 2:
                        self.assertEqual((L[i] >> j) & 1, (B[a] >> b) & 1)
            maximum = 0
            for cut in range(1 << 6):
                X = [i for i in range(n) if (cut >> (i // 2)) & 1]
                Ymask = xor_sum(1 << i for i in range(n) if not (cut >> (i // 2)) & 1)
                maximum = max(maximum, rank(B[i] & Ymask for i in X))
            self.assertLessEqual(pivot.r, maximum)
            self.assertLessEqual(maximum, 6 * pivot.r)

    def test_affine_support_and_correlated_block(self):
        # Equality-correlated bits are one block.  Treating them as two fair
        # independent bits would incorrectly change E[(-1)^(x+y)] from 1 to 0.
        phase = Phase(2, 0, (2, 2), (0, 0))
        model = ProductSum(phase, (Block((F(1, 2), 0, 0, F(1, 2))),))
        prepared = prepare_product(model)
        self.assertEqual(prepared.phase.n, 1)
        self.assertEqual(exact_product(model).value, ONE)
        wrong = ProductSum(phase, (Block((F(1, 2), F(1, 2))),) * 2)
        self.assertEqual(exact_product(wrong).value, ZERO)
        with self.assertRaises(ValueError):
            ProductSum(phase, (Block((1, 1)),))

    def test_zero_certificates_and_spread_validation(self):
        n = 32
        blocks = (Block((F(1, 2), F(1, 2))),) * n
        upper = tuple((1 << (j + 1)) if j % 2 == 0 else 0 for j in range(n))
        phase = Phase(n, 0, (0,) * n, upper)
        result = approximate_product(ProductSum(phase, blocks), 1, regime="full", eta=F(1, 2), e=0)
        self.assertFalse(result.exact)
        self.assertEqual(result.certificate["method"], "cross-cut smallness")
        self.assertEqual(result.certificate["minor_rank"], 8)
        self.assertTrue(C8(F(1, 1 << (n // 2))).abs_le(result.error_bound))
        constrained = ProductSum(Phase.zero(n), blocks, ONE, tuple(1 << j for j in range(n)), (0,) * n)
        self.assertEqual(approximate_product(constrained, 3, regime="full").certificate["method"], "linear compatibility smallness")
        hole = ProductSum(Phase.zero(2), (Block((1, 1, 1, 0)),))
        with self.assertRaises(ValueError):
            approximate_product(hole, 1, regime="full")
        self.assertEqual(approximate_product(hole, 1).value, C8(3))

    def test_dense_low_rank_scaling_family(self):
        n = 96
        phase = Phase(n, 0, (1,) * n, tuple(((1 << n) - 1) ^ ((1 << (j + 1)) - 1) for j in range(n)))
        model = ProductSum(phase, (Block((F(1, 2), F(1, 2))),) * n)
        result = exact_product(model)
        self.assertEqual(result.value, (ONE + I) / 2)
        self.assertEqual(result.stats["minor_rank"], 1)
        self.assertEqual(result.stats["joint_syndrome_rank"], 1)
        self.assertLessEqual(result.stats["max_states"], 2)
        self.assertLess(result.stats["convolution_updates"], 20 * n)


class PackingFourierTests(unittest.TestCase):
    def test_general_random_and_hypothesis(self):
        rng = random.Random(3201)
        for _ in range(30):
            n = rng.randrange(1, 7)
            fs = tuple(Factor((rng.randrange(1, 1 << n),), (1, rng.choice((0, F(1, 2), -F(1, 2))))) for _ in range(5))
            model = WeightedSum(random_phase(rng, n), fs, C8(F(1, 1 << n)))
            result = recursive_packing(model, 3, F(1, 2))
            self.assertTrue((result.value - brute_weighted(model)).abs_le(result.error_bound))
        allowed = WeightedSum(Phase.zero(2), (Factor((1, 2), (1, 1, 1, 0)),), C8(F(1, 4)))
        self.assertEqual(recursive_packing(allowed, 2, 1).value, C8(F(3, 4)))
        rejected = WeightedSum(Phase.zero(1), (Factor((1,), (1, I)),))
        with self.assertRaises(ValueError):
            recursive_packing(rejected, 2, F(1, 2))

    def test_mixed_pruning_is_not_exact_or_zero(self):
        n = 8
        factors = tuple(Factor((1, 1 << j), (1, 1, 1, 0)) for j in range(1, n))
        model = WeightedSum(Phase.zero(n), factors, C8(F(1, 1 << n)))
        result = recursive_packing(model, 1, 1)
        self.assertFalse(result.exact)
        self.assertNotEqual(result.value, ZERO)
        self.assertNotEqual(result.value, brute_weighted(model))
        self.assertGreater(result.stats["pruned"], 0)
        self.assertGreater(result.stats["gauss_leaves"], 0)
        self.assertTrue((result.value - brute_weighted(model)).abs_le(result.error_bound))

    def test_constant_factors_have_no_attenuation_gap_requirement(self):
        valid = WeightedSum(Phase.zero(1), (Factor((1,), (F(3, 4), F(3, 4))),), C8(F(1, 2)))
        self.assertEqual(recursive_packing(valid, 3, F(1, 2)).value, C8(F(3, 4)))
        phased = WeightedSum(Phase.zero(1), (Factor((1,), (3 * I / 4, 3 * I / 4)),), C8(F(1, 2)))
        self.assertEqual(recursive_packing(phased, 3, F(1, 2)).value, 3 * I / 4)
        invalid = WeightedSum(Phase.zero(1), (Factor((1,), (F(5, 4), F(5, 4))),), C8(F(1, 2)))
        with self.assertRaises(ValueError):
            recursive_packing(invalid, 3, F(1, 2))

    def test_packing_large_domain(self):
        n = 128
        model = WeightedSum(Phase.zero(n), tuple(Factor((1 << j,), (1, 0)) for j in range(n)), C8(F(1, 1 << n)))
        result = recursive_packing(model, 4, 1)
        self.assertEqual(result.value, ZERO)
        self.assertEqual(result.stats["nodes"], 1)
        self.assertEqual(result.stats["pruned"], 1)

    def test_full_fourier_and_phase_redistribution(self):
        # Pauli contraction, Corollary A.4. The observation sees only y1.
        # No frequency can cancel (-1)**y2, even though ker D is trivial.
        incompatible = WeightedSum(Phase.zero(2).add_bit(2, 2), (Factor((1,), (1, 2)),))
        self.assertEqual(brute_weighted(incompatible), ZERO)
        self.assertEqual(full_fourier(incompatible).scalar, ZERO)

        rng = random.Random(3202)
        vals = [0, 1, -1, I, LAMBDA, F(1, 2)]
        for _ in range(35):
            n = rng.randrange(1, 7)
            factors = tuple(Factor((rng.randrange(1 << n), rng.randrange(1 << n)), [rng.choice(vals) for _ in range(4)], rng.randrange(4)) for _ in range(3))
            model = WeightedSum(random_phase(rng, n), factors, C8(F(1, 1 << n)))
            expected = brute_weighted(model)
            self.assertEqual(exact_product(full_fourier(model)).value, expected)
            changed, info = redistribute_radical(model)
            self.assertEqual(brute_weighted(changed), expected)
            if not info["zero"]:
                self.assertEqual(rank(changed.phase.polar()), changed.phase.n)


class PauliTests(unittest.TestCase):
    def test_extraction_closure_and_exact_readout(self):
        rng = random.Random(4201)
        for _ in range(50):
            n, m = rng.randrange(1, 4), rng.randrange(8)
            axes = tuple(Pauli.canonical(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.choice((-1, 1))) for _ in range(m))
            target = Pauli.canonical(n, rng.randrange(1 << n), rng.randrange(1 << n), rng.choice((-1, 1)))
            x = rng.randrange(1 << n)
            grouped = grouped_closure(extract_pauli(axes, target, x))
            expected = C8(direct_pauli(axes, target, x))
            self.assertEqual(brute_weighted(grouped.weighted()), expected)
            result = specialized_packing(grouped, 4)
            self.assertTrue((result.value - expected).abs_le(result.error_bound))
            self.assertEqual(exact_product(full_fourier(grouped.weighted())).value, expected)

    def test_common_support_intersection_before_hull(self):
        # Forbid 10 and 11 in the same (alpha,gamma) plane.  Each individual
        # allowed set spans the plane; the combined domain forces alpha=0.
        data = PauliData(Phase.zero(2), ((1, 0), (1, 0)), ((2, 0), (2, 1)))
        grouped = grouped_closure(data)
        self.assertEqual(grouped.eliminated_dimensions, 1)
        self.assertEqual(grouped.h0, 1)
        self.assertEqual(grouped.unaries, ())
        self.assertEqual(grouped.planes, ())
        self.assertEqual(specialized_packing(grouped, 2).value, 2 * LAMBDA)

    def test_specialized_zero_and_erasure(self):
        n = 12
        grouped = GroupedPauli(Phase.zero(n), 2 * n, (), tuple(((1 << j, 1 << (j + 1)), 3) for j in range(0, n, 2)))
        result = specialized_packing(grouped, 1)
        self.assertFalse(result.exact)
        self.assertEqual(result.value, ZERO)
        exact = C8(F(3, 4) ** 6)
        self.assertTrue(exact.abs_le(result.error_bound))
        with self.assertRaises(ResourceLimit):
            resolve_grouped(grouped, tuple(1 << j for j in range(0, n, 2)), max_slices=1)


if __name__ == "__main__":
    unittest.main()
