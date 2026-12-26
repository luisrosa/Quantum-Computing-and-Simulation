"""M4 core search. Check witness coordinates, top extension and preflight caps."""
from itertools import combinations
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "controlled_contraction"))
from controlled_rerepresentation import find_rank_two_core, WorkCapExceeded


def wedge(a, b, n):
    return frozenset((1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                     if (((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1)


def combine(rows, mask):
    out = frozenset()
    for j, p in enumerate(rows):
        if mask >> j & 1:
            out ^= frozenset(m for m in p if m.bit_count() == 2)
    return out


class TestCoreSearch(unittest.TestCase):
    def verify(self, source, n, c, result):
        self.assertTrue(result.found)
        self.assertEqual(len(result.coordinates), len(result.core_basis))
        self.assertLessEqual(result.actual_defect, c)
        self.assertEqual(result.span_dimension - result.actual_defect, len(result.core_basis))
        for member, coords in zip(result.core_basis, result.coordinates):
            self.assertLess(coords, 1 << len(source))
            self.assertEqual(combine(source, coords), member)
        space = {combine(result.core_basis, mask) for mask in range(1 << len(result.core_basis))}
        self.assertEqual(len(space), 1 << len(result.core_basis))
        if result.kind == "top":
            self.assertEqual(len(result.support), 3)
            generators = [wedge(a, b, n) for a, b in combinations(result.support, 2)]
            self.assertEqual(space, {combine(generators, k) for k in range(8)})
        if result.kind == "star":
            a, = result.support
            self.assertTrue(space <= {wedge(a, x, n) for x in range(1 << n)})

    def test_single_probe_top(self):
        # A full three-dimensional top with no three-dimensional star.
        a, b, z = 0b11001, 0b10010, 0b00111
        u, v, w = wedge(a, b, 5), wedge(a, z, 5), wedge(b, z, 5)
        rows = (frozenset({0, 2}), u ^ v, v ^ w, w, u ^ frozenset({1}))
        result = find_rank_two_core(rows, 5, 0, max_search_work=5)
        self.verify(rows, 5, 0, result)
        self.assertEqual((result.kind, result.searched_forms, result.tested_candidates),
                         ("top", 1, 4))
        with self.assertRaises(WorkCapExceeded):
            find_rank_two_core(rows, 5, 0, max_search_work=4)

    def test_nontrivial_probe_and_witness(self):
        # The first two generators each have rank four. Their sum reveals
        # a member of the hidden top, even though neither generator does.
        u, v, w, extra = (frozenset({m}) for m in (3, 5, 6, 24))
        rows = (u ^ extra, v ^ extra, w, extra)
        result = find_rank_two_core(rows, 5, 1, max_search_work=15)
        self.verify(rows, 5, 1, result)
        self.assertEqual((result.kind, result.searched_forms), ("top", 3))
        self.assertFalse(find_rank_two_core(rows, 5, 0).found)

    def test_common_factor(self):
        rows = tuple(wedge(31, 1 << i, 5) for i in range(5))
        result = find_rank_two_core(rows, 5, 0, max_search_work=4)
        self.verify(rows, 5, 0, result)
        self.assertEqual(result.kind, "star")
        self.assertEqual(result.support, (31,))

    def test_zero_and_strict_rejection(self):
        rows = (frozenset({3, 12}),)
        self.assertFalse(find_rank_two_core(rows, 4, 0).found)
        self.verify(rows, 4, 1, find_rank_two_core(rows, 4, 1, max_search_work=0))
        self.verify((), 0, 0, find_rank_two_core((), 0, 0, max_search_work=0))


if __name__ == "__main__":
    unittest.main()
