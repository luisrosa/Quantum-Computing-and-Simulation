"""Independent truth-table oracles for the output-law construction.

Run: python -m unittest discover -s tests/volume2 -p test_volume2_output_law.py -v
Full hidden/endpoint enumeration is restricted to the small test oracles.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "controlled_contraction"))

from controlled_cubic import Affine, add, gf2_rank, substitute
from controlled_constraints import phase_value
from controlled_output_law import (
    StructuralConditionFailed, compile_fiber_law, decompose_rank_two,
)
from controlled_rerepresentation import WorkCapExceeded


def brute_law(d, b, phase):
    denominator = 1 << (d + b)
    return tuple(Fraction(sum((-1) ** phase_value(phase, k | (z << d))
                              for k in range(1 << d)) ** 2, denominator)
                 for z in range(1 << b))


def point_event(z, b):
    return tuple(Affine(1 << i, (z >> i) & 1) for i in range(b))


def graph_phase(a, quadratics):
    """f(k,x,y)=sum_i k_i (y_i+F_i(x)); normalized uniform graph law."""
    d = len(quadratics)
    terms = set()
    for i, q in enumerate(quadratics):
        terms.add((1 << i) | (1 << (d + a + i)))
        for m in q:
            value = (1 << i) | (m << d)
            if value in terms:
                terms.remove(value)
            else:
                terms.add(value)
    return d, a + d, frozenset(terms)


def invertible_affine_images(n, rng):
    rows = [1 << i for i in range(n)]
    for _ in range(5 * n):
        if n > 1:
            i, j = rng.sample(range(n), 2)
            rows[i] ^= rows[j]
    assert gf2_rank(rows) == n
    return [Affine(row, rng.randrange(2)) for row in rows]


class AffineCellTests(unittest.TestCase):
    def assert_cells(self, n, tests):
        cells = decompose_rank_two(n, tuple(tests))
        self.assertIsNotNone(cells)
        self.assertLessEqual(len(cells), 4)
        actual = [cell.point(i) for cell in cells for i in range(cell.size)]
        expected = {x for x in range(1 << n) if all(phase_value(q, x) == 0 for q in tests)}
        self.assertEqual(len(actual), len(set(actual)))
        self.assertEqual(set(actual), expected)
        return cells

    def test_affine_star_top_and_constants(self):
        self.assert_cells(4, ())
        self.assert_cells(3, (frozenset({1, 4, 0}), frozenset({2, 4})))
        self.assertEqual(self.assert_cells(3, (frozenset({0}),)), ())
        self.assert_cells(5, tuple(frozenset({1 | (1 << i), 1 << ((i + 1) % 5)})
                                  for i in range(1, 5)))
        self.assert_cells(3, (frozenset({3}), frozenset({5}), frozenset({6})))

    def test_affine_scrambling_preserves_original_coordinate_decomposition(self):
        rng = random.Random(7120)
        for n in range(3, 8):
            for _ in range(8):
                tests = tuple(frozenset({1 | (1 << i), 1 << rng.randrange(n)})
                              for i in range(1, n))
                images = invertible_affine_images(n, rng)
                scrambled = tuple(substitute(q, images) for q in tests)
                cells = self.assert_cells(n, scrambled)
                event = (Affine(rng.randrange(1 << n), rng.randrange(2)),)
                intersected = [part for c in cells if (part := c.intersect(event)) is not None]
                actual = {c.point(i) for c in intersected for i in range(c.size)}
                expected = {x for x in range(1 << n) if not event[0].value(x)
                            and all(not phase_value(q, x) for q in scrambled)}
                self.assertEqual(actual, expected)

    def test_individual_rank_two_does_not_suffice(self):
        self.assertIsNone(decompose_rank_two(4, (frozenset({3}), frozenset({12}))))


class FiberLawTests(unittest.TestCase):
    def assert_law(self, d, b, phase, *, defect=2):
        expected = brute_law(d, b, phase)
        law = compile_fiber_law(d, b, phase, max_core_defect=defect,
                                require_normalized=False)
        self.assertEqual(law.total_tickets, sum(expected) * (1 << b))
        for z, probability in enumerate(expected):
            self.assertEqual(law.mass(point_event(z, b)), probability)
        for parity in range(1 << b):
            exact = sum(p * (-1) ** ((z & parity).bit_count() & 1)
                        for z, p in enumerate(expected))
            self.assertEqual(law.parity_expectation(parity), exact)
        self.assertLessEqual(law.gauss_calls_per_query,
                             4 * (1 << (len(law.pencil_rows) + defect)))
        if sum(expected) == 1:
            histogram = Counter(law.sample_ticket(ticket) for ticket in range(1 << b))
            self.assertEqual(histogram, Counter({z: int(p * (1 << b))
                                                for z, p in enumerate(expected) if p}))
            width = law.minimum_random_bits
            reduced = Counter(law.sample_minimal_ticket(ticket) for ticket in range(1 << width))
            self.assertEqual(reduced, Counter({z: int(p * (1 << width))
                                               for z, p in enumerate(expected) if p}))
            self.assertEqual(min(p for p in expected if p), Fraction(1, 1 << width))
        else:
            with self.assertRaises(ValueError):
                law.sample_ticket(0)
        return law

    def test_variable_pencil_and_full_ticket_sampler(self):
        # k0*k1*z0 + k0*z1 + k1*z2: p(000)=1/2, p(z0=1)=1/8 per point.
        phase = frozenset({1 | 2 | 4, 1 | 8, 2 | 16})
        law = self.assert_law(2, 3, phase, defect=0)
        self.assertEqual(len(law.pencil_rows), 1)
        self.assertIsNotNone(law.affine_cells)
        self.assertEqual(sum(c.tickets for c in law.affine_cells), 8)
        self.assertEqual(sorted(c.point_tickets for c in law.affine_cells), [1, 4])

    def test_nonzero_core_defect_needs_signed_terms(self):
        d, b, phase = graph_phase(4, (frozenset({3}), frozenset({12})))
        with self.assertRaises(StructuralConditionFailed):
            compile_fiber_law(d, b, phase, max_core_defect=0)
        law = self.assert_law(d, b, phase, defect=1)
        self.assertIsNone(law.affine_cells)
        self.assertTrue(any(s.core.actual_defect == 1 for s in law.slices))

    def test_incremental_default_accounts_for_failed_probes(self):
        # Independent rank-two tests have a rank-four sum. A single fixed cap
        # of one accepts immediately. The default also pays for c=0.
        args = graph_phase(4, (frozenset({3}), frozenset({12})))
        best = compile_fiber_law(*args)
        fixed = compile_fiber_law(*args, max_core_defect=1)
        a, b = (law.slices[0].core for law in (best, fixed))
        self.assertEqual((a.actual_defect, a.allowed_defect), (1, 1))
        self.assertEqual(a.searched_forms, b.searched_forms + 1)
        self.assertEqual(a.tested_candidates, b.tested_candidates + 3)
        with self.assertRaises(WorkCapExceeded):
            compile_fiber_law(*args, max_core_search_work=15)
        self.assertTrue(compile_fiber_law(*args, max_core_search_work=16).normalized)
        for z in range(1 << args[1]):
            self.assertEqual(best.mass(point_event(z, args[1])), fixed.mass(point_event(z, args[1])))

    def test_high_rank_single_exception_is_cheap(self):
        d, b, phase = graph_phase(6, (frozenset({3, 12, 48}),))
        law = self.assert_law(d, b, phase, defect=1)
        self.assertEqual(law.gauss_calls_per_query, 2)

    def test_large_hidden_space_and_many_tests_with_zero_core_defect(self):
        # Uniform graph of F_i(x)=x0*x_(i+1), with eight independent radical tests.
        q = tuple(frozenset({1 | (1 << i)}) for i in range(1, 9))
        d, b, phase = graph_phase(9, q)
        law = compile_fiber_law(d, b, phase, max_core_defect=0, max_branches=4)
        self.assertEqual(law.total_tickets, 1 << b)
        self.assertEqual(law.gauss_calls_per_query, 2)
        self.assertEqual(len(law.affine_cells), 2)
        default = compile_fiber_law(d, b, phase, max_branches=4)
        self.assertEqual(default.gauss_calls_per_query, 2)
        with self.assertRaises(WorkCapExceeded):
            compile_fiber_law(d, b, phase, max_core_defect=8, max_branches=4)
        self.assertEqual(law.minimum_random_bits, 9)
        for index in range(20):
            z = law.sample_ticket((index * 6151) % (1 << b))
            x, y = z & ((1 << 9) - 1), z >> 9
            self.assertEqual(y, sum(phase_value(poly, x) << i for i, poly in enumerate(q)))

    def test_scrambled_endpoint_coordinates_and_affine_events(self):
        rng = random.Random(7121)
        d, b, phase = graph_phase(4, (frozenset({3}), frozenset({12})))
        images = [Affine(1 << i) for i in range(d)] + [
            Affine(q.mask << d, q.const) for q in invertible_affine_images(b, rng)]
        phase = substitute(phase, images)
        law = self.assert_law(d, b, phase, defect=1)
        exact = brute_law(d, b, phase)
        for _ in range(15):
            equations = tuple(Affine(rng.randrange(1 << b), rng.randrange(2))
                              for _ in range(rng.randrange(4)))
            expected = sum(p for z, p in enumerate(exact) if all(not q.value(z) for q in equations))
            self.assertEqual(law.mass(equations), expected)

    def test_random_cubic_fibers_against_amplitude_squares(self):
        rng = random.Random(7122)
        for d, b in ((0, 0), (0, 3), (1, 3), (2, 2), (3, 3), (4, 2)):
            candidates = [0]
            for degree in (1, 2, 3):
                candidates.extend(sum(1 << i for i in subset)
                                  for subset in combinations(range(d + b), degree)
                                  if sum(i < d for i in subset) <= 2)
            for _ in range(10):
                phase = frozenset(m for m in candidates if rng.randrange(4) == 0)
                self.assert_law(d, b, phase, defect=3)

    def test_normalized_deterministic_law_uses_no_random_bits(self):
        # sum_k (-1)^(k*z) produces the point mass at z=0.
        law = compile_fiber_law(1, 1, frozenset({3}))
        self.assertEqual(law.minimum_random_bits, 0)
        self.assertEqual(law.sample_minimal_ticket(0), 0)
        self.assertEqual(law.sample(random.Random(1)), 0)

    def test_rare_affine_conditioning_has_no_repeated_physical_sampling(self):
        class CountingRandom(random.Random):
            def __init__(self):
                super().__init__(7123)
                self.widths = []

            def getrandbits(self, k):
                self.widths.append(k)
                return super().getrandbits(k)

        law = compile_fiber_law(0, 20, frozenset())
        event = tuple(Affine(1 << j) for j in range(15))
        rng = CountingRandom()
        z = law.sample_conditioned(event, rng)
        self.assertEqual(z & ((1 << 15) - 1), 0)
        self.assertEqual(rng.widths, [5])
        self.assertEqual(law.mass(event), Fraction(1, 1 << 15))

    def test_nondyadic_conditioning_uses_exact_integer_tickets(self):
        law = compile_fiber_law(2, 3, frozenset({7, 9, 18}))
        event = (Affine(2), Affine(4))
        self.assertEqual(law.mass(event), Fraction(5, 8))

        class TicketSource:
            def __init__(self, ticket):
                self.draws = iter((7, ticket))  # force one rejected integer

            def getrandbits(self, width):
                if width != 3:
                    raise AssertionError("conditioning needs the next power of two")
                return next(self.draws)

        counts = Counter(law.sample_conditioned(event, TicketSource(t)) for t in range(5))
        self.assertEqual(counts, {0: 4, 1: 1})

    def test_infeasible_slice_still_charges_its_branches(self):
        # k1(1+xy)+k2(1+(1+y)z) forces opposite values of y. No affine
        # combination detects this. Add t tests on disjoint pairs of bits.
        for t in range(7):
            d, b = 2+t, 3+2*t
            x, y, z = (1 << (d+i) for i in range(3))
            terms = {1, 1 | x | y, 2, 2 | z, 2 | y | z}
            for j in range(t):
                terms.add((1 << (2+j)) | (3 << (d+3+2*j)))
            law = compile_fiber_law(d, b, frozenset(terms), require_normalized=False)
            self.assertFalse(law.slices)
            self.assertEqual(law.mass(), 0)
            self.assertEqual(law.charged_branches, 2 << t)
            with self.assertRaises(WorkCapExceeded):
                compile_fiber_law(d, b, frozenset(terms), require_normalized=False,
                                  max_branches=(2 << t)-1)

    def test_infeasible_slice_in_a_normalized_law(self):
        # An extra endpoint bit w turns on a nondegenerate pairing. One
        # unused hidden bit makes w=1 have mass one. The impossible w=0
        # slice is still expanded and charged, as in the previous test.
        for t in range(7):
            m = 2 + t
            d, b = 2*m + 1, 4 + 2*t
            x, y, z, w = (1 << (d+i) for i in range(4))
            terms = {1, 1 | x | y, 2, 2 | z, 2 | y | z}
            for j in range(t):
                terms.add((1 << (2+j)) | (3 << (d+4+2*j)))
            for i in range(m):
                terms.add(w | (1 << i) | (1 << (m+i)))
            law = compile_fiber_law(d, b, frozenset(terms))
            self.assertTrue(law.normalized)
            self.assertEqual(law.charged_branches, (2 << t) + 1)
            self.assertEqual(law.gauss_calls_per_query, 1)
            self.assertEqual(law.minimum_random_bits, b-1)
            self.assertEqual(law.mass((Affine(8),)), 0)
            self.assertEqual(law.mass((Affine(8, 1),)), 1)

    def test_normalization_and_caps_are_explicit(self):
        with self.assertRaises(ValueError):
            compile_fiber_law(1, 1, frozenset())
        with self.assertRaises(ValueError):
            compile_fiber_law(3, 0, frozenset({7}))
        phase = frozenset({7, 9, 18})
        with self.assertRaises(WorkCapExceeded):
            compile_fiber_law(2, 3, phase, max_pencil_slices=1)
        with self.assertRaises(WorkCapExceeded):
            compile_fiber_law(2, 3, phase, max_branches=1)
        with self.assertRaises(ValueError):
            compile_fiber_law(0, 0, frozenset()).sample_ticket(1)
        with self.assertRaises(ValueError):
            compile_fiber_law(0, 2, frozenset()).sample_conditioned((Affine(0, 1),), random.Random())


if __name__ == "__main__":
    unittest.main()
