"""Finite check of the supplemental M4 search. Standard library, Python 3.10+.

Compare against every rank-at-most-two subspace in four variables. Also test
five variables against an oracle that constructs all stars and all tops.
Use little-endian bit masks in the lexicographic basis of unordered pairs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random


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
    return 2 * (len(rows) + 1)


def candidates(n):
    stars = [{wedge(a, b, n) for b in range(1 << n)} for a in range(1, 1 << n)]
    tops = [{wedge(a, b, n) for a in t for b in t} for t in all_spaces(n, 3)]
    return stars, tops


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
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


if __name__ == "__main__":
    main()
