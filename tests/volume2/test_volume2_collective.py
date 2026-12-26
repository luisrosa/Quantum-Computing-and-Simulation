"""Independent dense checks for the symbolic collective constructors."""
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "controlled_contraction"))

from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum, TT
from controlled_rerepresentation import WorkCapExceeded
from controlled_collective import (
    WorkLedger, approximate_train, bicriteria_budget, choose_column,
    extract_columns, verify_train, _trace_stats,
)


def dense(value, cut):
    return [[value.value(a | (b << cut))
             for b in range(1 << (value.n - cut))]
            for a in range(1 << cut)]


def stats(matrix):
    rows, cols = len(matrix), len(matrix[0])
    gram = [[sum(matrix[i][b] * matrix[j][b] for b in range(cols))
             for j in range(rows)] for i in range(rows)]
    total = sum(gram[i][i] for i in range(rows))
    purity = sum(x * x for row in gram for x in row)
    masses, captures = [], []
    for b in range(cols):
        mass = sum(matrix[i][b] ** 2 for i in range(rows))
        q = sum(matrix[i][b] * gram[i][j] * matrix[j][b]
                for i in range(rows) for j in range(rows))
        masses.append(mass)
        captures.append(q / mass if mass else F(0))
    return total, purity, masses, captures


def project_prefix(vector, n, cut, columns, inverse):
    output = [F(0)] * len(vector)
    rank = len(columns)
    for suffix in range(1 << (n - cut)):
        cross = [sum(columns[i].value(row) * vector[row | (suffix << cut)]
                     for row in range(1 << cut)) for i in range(rank)]
        coefficients = [sum(inverse[i][j] * cross[j] for j in range(rank))
                        for i in range(rank)]
        for row in range(1 << cut):
            output[row | (suffix << cut)] = sum(
                columns[i].value(row) * coefficients[i] for i in range(rank))
    return output


class CollectiveTests(unittest.TestCase):
    def test_conditional_statistics_against_full_matrix(self):
        value = GSum(4, (
            BoundaryKernel(4, frozenset({5, 10}), (), F(2, 3)),
            BoundaryKernel(4, frozenset({3, 4}), (Affine(9, 1),), F(-3, 5)),
        ))
        total, purity, masses, captures = stats(dense(value, 2))
        result = choose_column(value, 2)
        address = result["column"]
        self.assertEqual(result["source_squared_norm"], total)
        self.assertEqual(result["purity"], purity)
        self.assertEqual(result["column_squared_norm"], masses[address])
        self.assertEqual(result["captured_squared_norm"], captures[address])
        self.assertGreaterEqual(captures[address], purity / total)
        self.assertGreater(result["work"]["four_copy_calls"], 0)

    def test_full_rank_hadamard_and_honest_cap(self):
        value = GSum(4, (BoundaryKernel(4, frozenset({5, 10})),))
        limited = extract_columns(value, 2, F(1, 10), max_rank=1)
        self.assertEqual(limited["status"], "rank_cap_exhausted")
        self.assertEqual(limited["error_squared"], 12)
        exact = extract_columns(value, 2, 0, max_rank=4)
        self.assertEqual(exact["status"], "certified")
        self.assertEqual(exact["rank"], 4)
        self.assertEqual(exact["error_squared"], 0)
        for step in exact["steps"]:
            self.assertEqual(step["captured"], 4)
        self.assertEqual(len(set(exact["column_addresses"])), 4)

    def test_approximate_train_equals_descending_projection_chain(self):
        value = GSum(4, (
            BoundaryKernel(4),
            BoundaryKernel(4, frozenset({5, 10, 1}), (), F(1, 128)),
        ))
        result = approximate_train(value, F(1, 100), target_rank=1)
        self.assertEqual(result["status"], "certified")
        self.assertTrue(all(cut["rank"] == 1 for cut in result["cuts"]))
        source = [value.value(x) for x in range(16)]
        projected = source[:]
        for cut in reversed(result["cuts"]):
            projected = project_prefix(projected, value.n, cut["split"],
                                       cut["columns"], cut["inverse_gram"])
        constructed = [result["train"].value(x) for x in range(16)]
        self.assertEqual(constructed, projected)
        error = sum((x - y) ** 2 for x, y in zip(source, constructed))
        self.assertGreater(error, 0)
        self.assertLessEqual(error, result["error_squared_bound"])
        self.assertLessEqual(result["error_squared_bound"], F(1, 100))
        self.assertLessEqual(result["train"].mass(), result["source_squared_norm"])

    def test_trace_scores_for_every_prefix_with_nonorthogonal_columns(self):
        value = GSum(4, (
            BoundaryKernel(4, frozenset({5, 10}), (), F(2, 3)),
            BoundaryKernel(4, frozenset({3, 4}), (Affine(9, 1),), F(-3, 5)),
        ))
        # Deliberately limit the search so a nontrivial projection remains.
        for r in (1, 2, 3):
            cut = extract_columns(value, 2, 0, max_rank=r, use_trace=True)
            self.assertEqual(cut["status"], "rank_cap_exhausted")
            if r > 1:
                self.assertNotEqual(cut["gram"][0][1], 0)
            query = _trace_stats(value, 2, cut["row_factors"],
                                 cut["inverse_gram"], WorkLedger())
            residual = dense(cut["residual"], 2)
            total, _, masses, gains = stats(residual)
            self.assertEqual(total, cut["error_squared"])
            for size in range(3):
                for bits in range(1 << size):
                    prefix = tuple((bits >> i) & 1 for i in range(size))
                    cols = range(bits, 4, 1 << size)
                    self.assertEqual(query(prefix), (
                        sum(masses[i] for i in cols),
                        sum(masses[i]*gains[i] for i in cols)))
        with self.assertRaises(WorkCapExceeded):
            limited = WorkLedger(max_gauss_calls=0)
            _trace_stats(value, 2, cut["row_factors"], cut["inverse_gram"], limited)

    def test_trace_and_residual_give_the_same_train(self):
        # The exactly invertible middle unfolding is a 4 by 4 Walsh matrix.
        value = GSum(4, (BoundaryKernel(4, frozenset({5, 10})),))
        results = [approximate_train(value, F(1, 100), target_rank=4,
                                     use_trace=mode) for mode in (False, True)]
        for result in results:
            addresses = tuple(cut["column_addresses"] for cut in result["cuts"])
            self.assertEqual(result["train"], results[0]["train"])
            self.assertEqual(verify_train(value, result["train"], addresses), 0)
            self.assertEqual([result["train"].value(i) for i in range(16)],
                             [value.value(i) for i in range(16)])
        self.assertEqual([o["work"]["gauss_calls"] for o in results], [1424, 270])
        self.assertEqual([o["work"]["four_copy_calls"] for o in results], [1164, 24])

    def test_certificate_checks_supplied_cores_and_addresses(self):
        value = GSum(4, (
            BoundaryKernel(4),
            BoundaryKernel(4, frozenset({5, 10, 1}), (), F(1, 128)),
        ))
        out = approximate_train(value, F(1, 100), target_rank=1)
        addresses = tuple(c["column_addresses"] for c in out["cuts"])
        train = out["train"]
        with patch("controlled_collective.extract_columns", side_effect=AssertionError):
            bound = verify_train(value, train, addresses)
        self.assertEqual(bound, out["error_squared_bound"])
        self.assertGreater(bound, 0)
        self.assertLessEqual(sum((value.value(x)-train.value(x))**2 for x in range(16)),
                             bound)
        for site in range(4):
            damaged = train.local_product({site: ((2, 0), (0, 2))})
            with self.assertRaises(ValueError):
                verify_train(value, damaged, addresses)
        for malformed in ((), (0,), addresses[1:], ((8,),)+addresses[1:],
                          ((-1,),)+addresses[1:], ((0, 0),)+addresses[1:]):
            with self.assertRaises(ValueError):
                verify_train(value, train, malformed)
        with self.assertRaises(WorkCapExceeded):
            verify_train(value, train, addresses, work=WorkLedger(max_gauss_calls=0))

        # Distinct addresses can still give linearly dependent columns.
        ones = GSum(2, (BoundaryKernel(2),))
        redundant = TT(((((1, 1),),) * 2, (((1,), (0,)),) * 2))
        with self.assertRaisesRegex(ValueError, "dependent selected columns"):
            verify_train(ones, redundant, ((0, 1),))

    def test_exact_train_and_zero_cases(self):
        value = GSum(3, (
            BoundaryKernel(3, frozenset({3}), (), F(2)),
            BoundaryKernel(3, frozenset({6}), (), F(-1, 3)),
        ))
        result = approximate_train(value, F(1, 10**8), target_rank=2)
        self.assertEqual(result["status"], "certified")
        self.assertEqual(result["error_squared_bound"], 0)
        self.assertEqual([value.value(x) for x in range(8)],
                         [result["train"].value(x) for x in range(8)])
        zero = GSum(3, (BoundaryKernel(3), BoundaryKernel(3, kappa=F(-1))))
        result = approximate_train(zero, F(1, 100), target_rank=1)
        self.assertEqual(result["train"].mass(), 0)
        self.assertEqual(verify_train(zero, result["train"], ()), 0)
        self.assertEqual(verify_train(value, result["train"], ()), value.mass())
        one = GSum(1, (BoundaryKernel(1, frozenset({1}), kappa=F(3)),))
        result = approximate_train(one, F(1, 100), target_rank=1)
        self.assertEqual([result["train"].value(i) for i in (0, 1)], [3, -3])
        self.assertEqual(verify_train(one, result["train"], ()), 0)
        with self.assertRaises(ValueError):
            verify_train(one, result["train"].scaled(2), ())

    def test_large_implicit_address_space(self):
        # A 2^40-entry matrix is processed from one atom, without a table.
        value = GSum(40, (BoundaryKernel(40, frozenset({1, 1 << 39})),))
        with patch.object(GSum, "value", side_effect=AssertionError("dense lookup")):
            result = extract_columns(value, 20, 0, max_rank=1)
        self.assertEqual(result["status"], "certified")
        self.assertEqual(result["rank"], 1)
        self.assertEqual(result["source_squared_norm"], 1 << 40)
        self.assertEqual(result["error_squared"], 0)
        self.assertGreater(result["work"]["four_copy_calls"], 0)
        self.assertLess(result["work"]["gauss_calls"], 100)

    def test_budget_and_explicit_work_caps(self):
        self.assertEqual(bicriteria_budget(1, 1, 3), 0)
        self.assertEqual(bicriteria_budget(F(9, 8), 1, 2), 9)
        value = GSum(4, (BoundaryKernel(4, frozenset({5, 10})),))
        with self.assertRaises(WorkCapExceeded):
            choose_column(value, 2, work=WorkLedger(max_gauss_calls=0))
        failed = approximate_train(value, F(1, 10), target_rank=1, max_rank=1)
        self.assertEqual(failed["status"], "rank_cap_exhausted")
        self.assertGreater(failed["cuts"][-1]["error_squared"], 0)

    def test_seeded_affine_supports_against_dense_oracles(self):
        rng = Random(3019)
        monomials = (0, 1, 2, 4, 3, 5, 6)
        for case in range(8):
            atoms = tuple(BoundaryKernel(
                3, frozenset(m for m in monomials if rng.randrange(2)),
                (Affine(rng.randrange(1, 8), rng.randrange(2)),),
                F(rng.choice((-3, -1, 1, 2)), rng.choice((1, 2, 5))))
                for _ in range(2))
            value = GSum(3, atoms)
            cut = 1 + case % 2
            total, purity, masses, captures = stats(dense(value, cut))
            if not total:
                continue
            chosen = choose_column(value, cut)
            self.assertEqual(chosen["purity"], purity)
            self.assertEqual(chosen["captured_squared_norm"],
                             captures[chosen["column"]])
            exact = extract_columns(value, cut, 0, max_rank=2)
            self.assertEqual(exact["status"], "certified")
            self.assertEqual(exact["error_squared"], 0)

    def test_two_atoms_with_large_exact_middle_rank(self):
        m = 6
        diagonal = tuple(Affine((1 << i) | (1 << (m + i))) for i in range(m))
        point = tuple(Affine(1 << i) for i in range(2 * m))
        value = GSum(2 * m, (
            BoundaryKernel(2 * m, support=point),
            BoundaryKernel(2 * m, support=diagonal, kappa=F(1, 1 << m)),
        ))
        # Exact middle rank is 64, while every selected approximate bond is one.
        result = approximate_train(value, F(1, 2), target_rank=1, max_rank=1)
        self.assertEqual(result["status"], "certified")
        self.assertTrue(all(cut["rank"] == 1 for cut in result["cuts"]))
        self.assertLessEqual(result["error_squared_bound"], F(1, 2))
        self.assertGreater(result["work"]["four_copy_calls"], 0)


if __name__ == "__main__":
    unittest.main()
