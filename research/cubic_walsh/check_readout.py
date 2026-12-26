"""Check M6's three sign readouts. Run from the project root with Python 3.10+.

Graph cases use Proposition 3 as oracle. Separate small variants replace
the graph cubic by disjoint monomials and evaluate the entire Walsh sum.
Only the width-17 variants satisfy the global rank threshold.
"""
from collections import Counter
from itertools import combinations
from random import Random

from hidden_layout import basis, value
from one_sided_readout import centroid_readout, readout, single_centroid_readout


def mask(*bits):
    return sum(1 << i for i in bits)


def shear(poly, i, j):
    """Substitute x_i <- x_i + x_j, cancel equal monomials over F2."""
    m, k = 1 << i, 1 << j
    out = set(poly)
    for term in poly:
        if term & m:
            out.symmetric_difference_update({(term ^ m) | k})
    return out


def old_address(x, steps, *, dual=False):
    for i, j in reversed(steps):
        if dual:
            i, j = j, i
        x ^= ((x >> j) & 1) << i
    return x


def case(m, edges, trial, rng):
    # The five-bit groups are first, then vertex and edge bits, then padding.
    pad = len(edges) % 2
    r = 6*m + len(edges) + pad
    n = 2*r + 1
    unused = {5*m+i for i in range(m) if all(i not in e for e in edges)}
    if pad:
        unused.add(r - 1)
    active = ((1 << r) - 1) ^ mask(*unused)
    shift = (0, 7, rng.randrange(1 << r), rng.randrange(1 << r))[trial]
    cf, cg = ((0, 0), (0, 0), (0, 0), (rng.randrange(2), 1))[trial]
    P = {mask(*tri) for v in range(m)
         for tri in combinations(range(5*v, 5*v+5), 3)}
    P |= {mask(5*m+u, 5*m+v, 6*m+j) for j, (u, v) in enumerate(edges)}
    bilinear = {mask(i, r+i) for i in range(r)}
    qb = {mask(2*r, r+i, r+i+1) for i in range(0, r, 2)}
    qc = {mask(2*r, i, i+1) for i in range(0, r, 2)}
    translated = set()
    for term in P:
        subset = term & shift
        while True:
            translated.symmetric_difference_update({term ^ subset})
            if not subset:
                break
            subset = (subset - 1) & (term & shift)
    translated.discard(0)  # P(d+v_0) + P(v_0)
    f = P ^ bilinear ^ qb ^ {mask(i+r) for i in range(r) if (shift >> i) & 1}
    g = {term << r for term in translated} ^ bilinear ^ qc ^ {mask(2*r)}
    g ^= {mask(i) for i in range(r) if (shift >> i) & 1}
    if cf:
        f.add(0)
    if cg:
        g.add(0)
    steps = [rng.sample(range(n), 2) for _ in range(2*n)]
    for i, j in steps:
        f = shear(f, i, j)
        g = shear(g, j, i)

    def q(x):
        return sum((x >> j) & (x >> (j+1)) & 1 for j in range(0, r, 2)) % 2

    # Independent direct evaluation of both phases at sampled addresses.
    for _ in range(16):
        x, y = rng.randrange(1 << n), rng.randrange(1 << n)
        X, Y = old_address(x, steps), old_address(y, steps, dual=True)
        assert ((x & y).bit_count() ^ (X & Y).bit_count()) % 2 == 0
        end = (1 << r) - 1
        a, b, h = X & end, (X >> r) & end, X >> (2*r)
        c, d, i = Y & end, (Y >> r) & end, Y >> (2*r)
        assert value(f, x) == ((value(P, a) + ((a ^ shift) & b).bit_count()
                                 + h*q(b) + cf) % 2)
        assert value(g, y) == ((value(P, d ^ shift) + value(P, shift)
                                 + ((d ^ shift) & c).bit_count()
                                 + i*(q(c)+1) + cg) % 2)

    result = readout(n, f, value(g, 0))
    sign, A, B0, a_star = result.sign, result.long_space, result.probes, result.witness
    for alt in (centroid_readout(n, f, g), single_centroid_readout(n, f, value(g, 0))):
        assert len(basis(A + alt.long_space)) == len(alt.long_space) == r
        assert len(basis(B0 + alt.probes)) == len(alt.probes) == r-len(unused)
        assert sign == alt.sign
        assert (old_address(alt.witness, steps) ^ shift) & active == 0
    assert len(basis(A)) == r
    assert len(basis(B0)) == r-len(unused)
    assert all((old_address(x, steps) >> r) == 0 for x in A)
    assert all(old_address(x, steps) & ~(active << r) == 0 for x in B0)
    assert (old_address(a_star, steps) ^ shift) & active == 0
    assert sign == (-1) ** (value(P, shift) ^ cf ^ cg)
    return n, pad, len(unused) - pad, sign


def graph_cases():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    rng = Random(761)
    cases = [(3, []), (3, [(0, 1)]), (3, [(0, 1), (1, 2)]),
             (3, list(combinations(range(3), 2))),
             (4, [(0, 1), (2, 3)]),
             (4, list(combinations(range(4), 2)))]
    overall = Counter()
    for m, edges in cases:
        for trial in range(4):
            n, pad, isolated, sign = case(m, edges, trial, rng)
            overall['passed'] += 1
            overall['sign_positive' if sign == 1 else 'sign_negative'] += 1
            overall['padded'] += pad
            overall['with_isolates'] += bool(isolated)
            overall['constant_flips'] += trial == 3
        print(f"m={m}, E={len(edges)}, n={n}, pad={pad}, isolates={isolated}  4 passed",
              flush=True)
    print(dict(overall))


def fwht(v):
    out = v[:]
    k = 1
    while k < len(v):
        for base in range(0, len(v), 2*k):
            for p in range(base, base+k):
                a, b = out[p], out[p+k]
                out[p], out[p+k] = a+b, a-b
        k *= 2
    return out


def coefficients(table):
    a = table[:]
    k = 1
    while k < len(a):
        for v in range(len(a)):
            if v & k:
                a[v] ^= a[v ^ k]
        k *= 2
    assert all(i.bit_count() <= 3 for i, z in enumerate(a) if z)
    return {i for i, z in enumerate(a) if z}


def check(r, v, rng, c, d):
    n = 2*r + 1
    steps = [rng.sample(range(n), 2) for _ in range(3*n)]
    mask = (1 << r) - 1

    def P(x):
        return sum((x >> j) & 7 == 7 for j in range(0, min(r-2, 6), 3)) & 1

    def q(x):
        return sum((x >> j) & 3 == 3 for j in range(0, r, 2)) & 1

    def left(x):
        a, b, h = x & mask, (x >> r) & mask, x >> (2*r)
        return (P(a) + ((a ^ v) & b).bit_count() + h*q(b) + c) % 2

    def right(y):
        z, u, i = y & mask, (y >> r) & mask, y >> (2*r)
        return (P(u ^ v) + P(v) + ((u ^ v) & z).bit_count()
                + i*(q(z)+1) + d) % 2

    f = [left(old_address(x, steps)) for x in range(1 << n)]
    g = [right(old_address(y, steps, dual=True)) for y in range(1 << n)]
    F, G = coefficients(f), coefficients(g)
    assert all(value(F, x) == f[x] and value(G, x) == g[x]
               for x in (range(1 << n) if r < 8 else range(0, 1 << n, 107)))
    sign = centroid_readout(n, F, G).sign
    assert sign == single_centroid_readout(n, F, value(G, 0)).sign
    if r >= 8:
        assert sign == readout(n, F, value(G, 0)).sign
    walsh = fwht([(-1)**z for z in f])
    raw = sum(x*(-1)**y for x, y in zip(walsh, g))
    assert sign * raw > 0
    bias = sum((-1)**P(x) for x in range(1 << r))
    assert raw == sign * ((1 << (3*r)) + (1 << r)*bias**2)
    return sign


def full_walsh_cases():
    if not __debug__:
        raise SystemExit("Enable assertions")
    rng = Random(51234)
    counts = Counter()
    for r in (4, 6, 8):
        for c, d in ((0, 0), (0, 1), (1, 0), (1, 1)):
            for v in ((7,) if r == 8 else (0, 7, rng.randrange(1 << r))):
                sign = check(r, v, rng, c, d)
                counts[2*r+1, sign] += 1
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    graph_cases()
    full_walsh_cases()
