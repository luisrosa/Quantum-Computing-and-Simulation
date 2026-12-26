"""Small independent enumerations for the prescribed-cut and Pauli examples."""
from fractions import Fraction as F
from pathlib import Path
import json
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "code" / d) for d in ("weighted_quadratic", "controlled_contraction")]
from algebra import C8, LAMBDA, ONE, ZERO, Phase
from algorithms import Block, ProductSum, ResourceLimit, approximate_product
from certificate_rationals import decode_rational, encode_rational
from controlled_cubic import Affine
from controlled_trellis import WeightedGaussianChart
from pauli import Pauli, extract_pauli, grouped_closure, specialized_packing
from prefix_suffix import evaluate_cut


def brute(chart):
    value = F()
    for x in range(1 << chart.n):
        if any((x & eq.mask).bit_count() % 2 != eq.const for eq in chart.constraints):
            continue
        term = chart.kappa * (-1)**sum(x & m == m for m in chart.phase)
        for k, table in zip(chart.block_sizes, chart.tables):
            term *= table[x % (1 << k)]
            x >>= k
        value += term
    return C8(value)


class PrefixSuffix(unittest.TestCase):
    def test_all_cuts(self):
        rng = random.Random(1729)
        for _ in range(50):
            sizes = tuple(rng.randint(1, 2) for _ in range(3))
            n = sum(sizes)
            phase = frozenset(i for i in range(1 << n)
                              if i.bit_count() <= 2 and rng.randrange(2))
            eqs = tuple(Affine(rng.randrange(1 << n), rng.randrange(2))
                        for _ in range(rng.randrange(4)))
            tables = tuple(tuple(F(rng.choice((-2, -1, 1, 2)), 3)
                                 for _ in range(1 << k)) for k in sizes)
            chart = WeightedGaussianChart(sizes, phase, eqs + eqs[:1], tables, F(-5, 2))
            expected = brute(chart)
            previous = None
            for cut in range(4):
                row = evaluate_cut(chart, cut, F(1, 1024))
                self.assertEqual(row.value, expected)
                self.assertTrue(row.exact)
                mass = decode_rational(row.certificate["mass_bound"])
                if previous is not None:
                    self.assertLessEqual(mass, previous)
                previous = mass

    def test_signed_merge(self):
        for b in (8, 64, 256):
            chart = WeightedGaussianChart((1, 1, 1), frozenset({3, 5}), (Affine(6, 1),),
                ((1, 1-F(1, 2**b)), (F(1, 2),)*2, (F(1, 2),)*2), 2**b)
            for cut, p, transitions in ((0, b+11, 0), (1, 10, 2), (3, None, 8)):
                row = evaluate_cut(chart, cut, F(1, 1024), regime="full")
                self.assertEqual(row.value, ONE / 2)
                self.assertEqual(row.stats["suffix_calls"], int(cut != 3))
                self.assertEqual(row.certificate["suffix_precision"], p)
                self.assertEqual(row.stats["prefix_transitions"], transitions)
            for cap in ("max_transitions", "max_frontier_states", "max_suffix_states"):
                with self.assertRaises(ResourceLimit):
                    evaluate_cut(chart, 1, F(1, 1024), **{cap: 0})

    def test_support_and_smallness(self):
        chart = WeightedGaussianChart((1, 2), frozenset(), (), ((0, 1), (0, 1, 1, 1)))
        with self.assertRaises(ValueError):
            evaluate_cut(chart, 0, F(1, 8))
        with self.assertRaises(ValueError):
            evaluate_cut(chart, 1, F(1, 8), regime="full")
        self.assertEqual(evaluate_cut(chart, 1, F(1, 8)).value, C8(3))
        small = WeightedGaussianChart((1,), frozenset(), (), ((1, 1),), F(1, 32))
        row = evaluate_cut(small, 0, F(1, 8))
        self.assertEqual((row.value, row.error_bound, row.stats["suffix_calls"]), (ZERO, F(1, 16), 0))
        empty = WeightedGaussianChart((1,), frozenset(), (), ((0, 0),))
        self.assertTrue(evaluate_cut(empty, 0, F(1, 8)).exact)

        # The prefix character on the first bit of an eight-edge matching
        # gives two distinct rows. Each row is pruned by the same minor.
        phase = frozenset({3} | {3 << j for j in range(1, 17, 2)})
        matching = WeightedGaussianChart((1,)*17, phase, (), ((F(1, 2),)*2,)*17)
        row = evaluate_cut(matching, 1, F(1, 2))
        self.assertEqual((row.value, row.error_bound, row.stats["suffix_calls"]),
                         (ZERO, F(1, 2), 2))
        self.assertEqual([c["minor_rank"] for c in row.certificate["suffix_certificates"]],
                         [8, 8])

    def test_large_mass_json(self):
        n = 128
        x = F(1, 2**n)
        product = ProductSum(Phase.zero(n), (Block((1, x)),) * n)
        row = approximate_product(product, 1, regime="full")
        data = json.loads(json.dumps(row.certificate))
        self.assertEqual(decode_rational(data["mass_upper"]), (1+x)**n)
        self.assertTrue(data["mass_upper"].startswith("qhex1:"))
        self.assertIn(data["mass_upper"], repr(row.value))
        self.assertEqual(decode_rational(encode_rational(-((1+x)**n))), -((1+x)**n))

    def test_grouped_xyx(self):
        x, y = Pauli.canonical(1, 1, 0), Pauli.canonical(1, 1, 1)
        data = extract_pauli((x, y, x), y, 0)
        grouped = grouped_closure(data)
        self.assertEqual((data.phase.n, grouped.phase.n, grouped.h0), (2, 1, 2))
        self.assertEqual(specialized_packing(grouped, 2).value, -(ONE+LAMBDA) / 2)
