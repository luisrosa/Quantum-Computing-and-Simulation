"""Finite check of the M4 one-plane search. Standard library, Python 3.10+.

Compare against every rank-at-most-two subspace in four variables. Also test
five variables against an oracle that constructs all stars and all tops.
In 6 to 24 variables, enumerate subspaces in coefficient coordinates.
Use little-endian bit masks in the lexicographic basis of unordered pairs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from pathlib import Path
import sys


def reduce_by(x, rows):
    for row in rows:
        x = min(x, x ^ row)
    return x


def basis(vectors):
    """Reduced basis over F2 in descending order of pivot."""
    rows = []
    for v in vectors:
        v = reduce_by(v, rows)
        if v:
            rows = sorted([min(u, u ^ v) for u in rows] + [v], reverse=True)
    return tuple(rows)


def span(rows):
    values = [0]
    for v in rows:
        values += [x ^ v for x in values]
    return values


def all_spaces(n, dim=None):
    """Enumerate subspaces via one-dimensional extensions, independent of the search."""
    level = {frozenset([0])}
    for k in range(n + 1):
        if dim is None or k == dim:
            yield from level
        if dim == k or k == n:
            break
        level = {s | frozenset(x ^ u for x in s)
                 for s in level for u in range(1, 1 << n) if u not in s}


@lru_cache(None)
def wedge(a, b, n):
    return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
               for k, (i, j) in enumerate(combinations(range(n), 2)))


@lru_cache(None)
def row_plane(form, n):
    rows = [0] * n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if (form >> k) & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return basis(rows)


def nullity(columns):
    """Dimension of the kernel of a binary linear map."""
    return len(columns) - len(basis(columns))


def accepts(rows, n, c):
    """Decision version. Each quotient image is a remainder modulo rows."""
    d = len(rows) - c
    if d <= 0:
        return True
    pivots = basis(rows)
    r = n * (n - 1) // 2

    def columns(a):
        return [reduce_by(wedge(a, 1 << j, n), pivots) for j in range(n)]

    for form in span(rows[:c + 1])[1:]:
        plane = row_plane(form, n)
        if len(plane) != 2:
            continue
        a, b = plane
        ca, cb = columns(a), columns(b)
        # Divide out the one-dimensional kernel of x -> a wedge x.
        if any(nullity(col) - 1 >= d for col in
               (ca, cb, [x ^ y for x, y in zip(ca, cb)])):
            return True
        if d == 3 and nullity([x | (y << r) for x, y in zip(ca, cb)]) > 2:
            return True
    return False


def check_production(rows, n, c, expected):
    """Independently decode both coordinate and geometric witnesses."""
    from controlled_rerepresentation import find_rank_two_core
    monomials = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    polars = tuple(frozenset(m for k, m in enumerate(monomials) if x >> k & 1)
                   for x in rows)
    result = find_rank_two_core(polars, n, c)
    assert result.found == expected
    assert result.searched_forms <= (1 << (c + 1)) - 1
    assert result.tested_candidates <= (3 + int(len(rows) - c == 3)) * result.searched_forms
    if not expected:
        assert not result.coordinates and not result.core_basis
        return
    witnesses = [sum(1 << k for k, m in enumerate(monomials) if m in p)
                 for p in result.core_basis]
    assert len(basis(witnesses)) == len(witnesses) == len(result.coordinates)
    assert len(rows) - len(witnesses) == result.actual_defect <= c
    for x, mask in zip(witnesses, result.coordinates):
        assert mask < 1 << len(rows)
        for j, v in enumerate(rows):
            if (mask >> j) & 1:
                x ^= v
        assert x == 0
    if result.kind == "star":
        a, = result.support
        # If B = a wedge x and a_i = 1 then row i of B is x + x_i a.
        # Reconstruct x modulo a without enumerating all 2^n possibilities.
        assert 0 < a < (1 << n)
        pivot = (a & -a).bit_length() - 1
        for form in witnesses:
            row = 0
            for k, (i, j) in enumerate(combinations(range(n), 2)):
                if (form >> k) & 1 and pivot in (i, j):
                    row |= 1 << (i ^ j ^ pivot)
            assert wedge(a, row, n) == form
    elif result.kind == "top":
        assert len(basis(result.support)) == 3
        assert basis(witnesses) == basis(wedge(a, b, n)
                                         for a, b in combinations(result.support, 2))
    else:
        assert result.kind == "zero" and not witnesses


def check_space(space, n, maximum, rng):
    rows = basis(sorted(space))
    assert frozenset(span(rows)) == space
    # A different choice of initial flag should preserve the answer.
    alt = list(rows)
    if len(rows) >= 2:
        alt[0] ^= alt[-1]
    rng.shuffle(alt)
    for c in range(len(rows) + 1):
        expected = len(rows) - c <= maximum
        for ordered in (rows, alt):
            assert accepts(ordered, n, c) == expected, (n, ordered, c, maximum)
            if "--repo" in sys.argv:
                check_production(ordered, n, c, expected)
    return 2 * (len(rows) + 1)


def candidates(n):
    stars = [{wedge(a, b, n) for b in range(1 << n)} for a in range(1, 1 << n)]
    tops = [{wedge(a, b, n) for a in t for b in t} for t in all_spaces(n, 3)]
    return stars, tops


def larger_ambient_spaces():
    """Enumerate every subspace of the small coefficient space, independently
    of the star/top description. Vary the ambient dimension and hide a core
    by changing both the ground-space basis and the list of generators.
    """
    rng = Random(420171)

    def mix(rows):
        rows = list(rows)
        if len(rows) > 1:
            for _ in range(5 * len(rows)):
                i, j = rng.sample(range(len(rows)), 2)
                rows[i] ^= rows[j]
        rng.shuffle(rows)
        return rows

    decisions = cases = 0
    subspaces = {r: sorted(all_spaces(r), key=len, reverse=True) for r in range(1, 7)}
    for n in (6, 7, 8, 10, 16, 24):
        for r in range(1, 7):
            for family in ("unstructured", "star", "top"):
                for _ in range(3):
                    a, b, c, *rest = mix(1 << i for i in range(n))
                    rows = []
                    if family == "star":
                        rows = [wedge(a, x, n) for x in (b, c, *rest)][:min(r, 4)]
                    if family == "top":
                        rows = [wedge(a, b, n), wedge(b, c, n), wedge(c, a, n)][:r]
                    while len(rows) < r:
                        v = rng.getrandbits(n * (n - 1) // 2)
                        if len(basis([*rows, v])) > len(rows):
                            rows.append(v)
                    rows = mix(rows)
                    # span() indexes the resulting forms by their coefficient masks.
                    good = {x for x, form in enumerate(span(rows))
                            if len(row_plane(form, n)) <= 2}
                    best = next(len(t).bit_length() - 1 for t in subspaces[r] if t <= good)
                    for cap in range(r + 1):
                        expected = r - cap <= best
                        assert accepts(rows, n, cap) == expected
                        if "--repo" in sys.argv:
                            check_production(rows, n, cap, expected)
                        decisions += 1
                    cases += 1
        row_plane.cache_clear()
        wedge.cache_clear()
    print(f"n=6,7,8,10,16,24: {cases} cases, {decisions} decisions")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    if "--repo" in sys.argv:
        root = Path(__file__).resolve().parents[1]
        sys.path.insert(0, str(root / "code" / "controlled_contraction"))
        print("Checking both the independent decision test and the implementation witnesses.")
    rng = Random(20261225)
    spaces = list(all_spaces(6))
    assert len(spaces) == 2825
    # Direct rank criterion, independent of classification into stars and tops.
    good = [t for t in spaces if all(len(row_plane(x, 4)) <= 2 for x in t)]
    stars, tops = candidates(4)
    checks = 0
    types = Counter()
    for s in spaces:
        maximum = max(len(t) for t in good if t <= s).bit_length() - 1
        checks += check_space(s, 4, maximum, rng)
        types[any(t <= s for t in stars), any(t <= s for t in tops)] += 1
    assert types == {(False, False): 2654, (True, True): 141,
                     (True, False): 15, (False, True): 15}
    print(f"n=4: {len(spaces)} subspaces, {checks} decisions, 15 top-only spaces")

    # In dimension five, stars can have dimension four. Test every full star
    # and top, then seeded subspaces across all dimensions. This oracle uses
    # the classification but no search for an unknown common factor or plane.
    stars, tops = candidates(5)
    samples = stars + tops
    for r in range(11):
        for _ in range(12):
            rows = ()
            while len(rows) < r:
                rows = basis((*rows, rng.randrange(1 << 10)))
            samples.append(set(span(rows)))
    checks = 0
    for s in samples:
        maximum = max(len(s & t) for t in stars + tops).bit_length() - 1
        checks += check_space(s, 5, maximum, rng)
    print(f"n=5: {len(samples)} cases, {checks} decisions")
    larger_ambient_spaces()


if __name__ == "__main__":
    main()
