"""Extended one-sided checks. Requires NumPy and enabled assertions.

M6 tests the general estimator on two complete graphs, with the width
shortcut disabled. M7 builds both truth tables at width 20. The left
input to the algorithm is recovered by a full subset transform. The
reference value uses the full signed Walsh transform and the right table.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import numpy as np

from check_readout import mask, shear
from one_sided_readout import estimate
from path_readout import path_overlap


def check_dense_graph(m):
    edges = list(combinations(range(m), 2))
    r = 6*m + len(edges) + len(edges) % 2
    n = 2*r + 1
    f = {mask(*tri) for v in range(m) for tri in combinations(range(5*v, 5*v+5), 3)}
    f |= {mask(5*m+u, 5*m+v, 6*m+j) for j, (u, v) in enumerate(edges)}
    f |= {mask(i, r+i) for i in range(r)}
    f |= {mask(2*r, r+i, r+i+1) for i in range(0, r, 2)}
    # The first triple is the shift, so P(shift)=1. Both constants are zero.
    f |= {mask(r), mask(r+1), mask(r+2)}
    rng = Random(566+m)
    for _ in range(3*n):
        f = shear(f, *rng.sample(range(n), 2))
    eta = Fraction(1, 4)
    coefficient, mode = estimate(n, f, 0, eta, shortcuts=False)
    assert mode == "quadratic" and coefficient < 0
    # The only independent sets are the empty set and the singletons.
    exact = (Fraction(3, 8)**m * Fraction(m+1, 1 << m))**2
    upper = -4*coefficient - 1
    assert 0 <= upper - exact <= eta
    print(f"M6 complete graph on {m} vertices, width {n}, squared-bias error {upper-exact}")


def dual_tables(n, rng):
    index = np.arange(1 << n, dtype=np.uint32)
    right = [((index >> j) & 1).astype(np.uint8) for j in range(n)]
    left = [a.copy() for a in right]
    for _ in range(n*7):
        i, j = rng.sample(range(n), 2)
        left[i] ^= left[j]
        right[j] ^= right[i]
    return left, right


def path_tables(left, right, shift, rng):
    """Build both phases directly at m=3, with seven data bits per side."""
    a, b, h = left[:7], left[7:14], left[14:]
    c, d, i = right[:7], right[7:14], right[14:]
    v = [(shift >> j) & 1 for j in range(7)]

    def p(x):
        return x[0] & ((x[1] & x[2]) ^ (x[3] & x[4]) ^ (x[5] & x[6]))

    f = p(a)
    g = p([x ^ y for x, y in zip(d, v)]) ^ p(v)
    for j in range(7):
        f ^= (a[j] ^ v[j]) & b[j]
        g ^= (d[j] ^ v[j]) & c[j]
    for j in (0, 2, 4):
        f ^= h[j] & h[j+1]
        g ^= i[j] & i[j+1]
        f ^= np.where(b[j+1], h[j] & b[j], h[j+1] & b[j+2])
        g ^= np.where(c[j+1], i[j+1] & c[j], i[j] & c[j+2])
    return f ^ rng.randrange(2), g ^ rng.randrange(2)


def transform(table):
    """Recover ANF coefficients and unnormalized Walsh coefficients."""
    anf = table.copy()
    walsh = 1 - 2*table.astype(np.int32)
    for j in range(20):
        z = anf.reshape(-1, 2, 1 << j)
        z[:, 1, :] ^= z[:, 0, :]
        z = walsh.reshape(-1, 2, 1 << j)
        u = z[:, 0, :].copy()
        z[:, 0, :] += z[:, 1, :]
        z[:, 1, :] = u - z[:, 1, :]
    return set(map(int, np.flatnonzero(anf))), walsh


def check_full_path():
    rng = Random(3514151)
    checks = Counter()
    for block in range(8):
        left, right = dual_tables(20, rng)
        for shift in range(16*block, 16*block+16):
            f, g = path_tables(left, right, shift, rng)
            coefficients, walsh = transform(f)
            assert all(x.bit_count() <= 3 for x in coefficients)
            # Individual transform entries are at most 2^20 in magnitude.
            # Accumulating the full dot product requires a wider integer.
            numerator = np.sum(walsh * (1 - 2*g.astype(np.int32)), dtype=np.int64)
            expected = Fraction(int(numerator), 1 << 30)
            value = path_overlap(20, coefficients, int(g[0]))
            assert expected == value
            checks[value] += 1
    assert set(checks) == {Fraction(1809, 4096), Fraction(-1809, 4096)}
    print("M7 full width-20 Walsh transforms, all 128 shifts", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for vertices in (3, 4):
        check_dense_graph(vertices)
    check_full_path()
