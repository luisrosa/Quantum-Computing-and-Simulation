"""M7 exact readout versus full Walsh sums on every shift for m=1,2.

Generate both polynomials from their definitions, scramble the paired
bases and recover only the left ANF. Compare the transfer calculation
both with enumerated transitions and with complete output histograms.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from hidden_layout import value
from path_readout import path_magnitude, path_overlap


def collision_abs(m):
    """Compute the magnitude by enumerating the local transitions."""
    counts = {s: 1 for s in product((0, 1), repeat=2)}
    for _ in range(m):
        nxt = {s: 0 for s in counts}
        for (x, y), count in counts.items():
            for u, v, i, j in product((0, 1), repeat=4):
                if i*x == j*y and (1-i)*u == (1-j)*v:
                    nxt[u, v] += count
        counts = nxt
    return Fraction(3, 8) + Fraction(1, 4 << m) + Fraction(sum(counts.values()), 2**(4*m+3))


def check_histogram(m):
    """Count collisions directly, without using a recurrence."""
    odd_positions = sum(1 << (2*j+1) for j in range(m))

    def output(b):
        left = b & (odd_positions >> 1) & (b >> 1)
        right = (b >> 1) & odd_positions & ~b
        return left | right

    size = 1 << (2*m+1)
    histogram = Counter(output(b) for b in range(size))
    collisions = Fraction(sum(c*c for c in histogram.values()), size*size)
    expected = Fraction(3, 8) + Fraction(1, 4 << m) + collisions/2
    assert path_magnitude(m) == collision_abs(m) == expected


def phase(x, m, v, right):
    """Evaluate the original path phase on either side."""
    r = 2*m+1
    mask = (1 << r) - 1
    a, b, h = x & mask, (x >> r) & mask, x >> (2*r)
    if right:
        a, b = b, a

    def pairs(t):
        return sum(((t >> (2*j)) & 3) == 3 for j in range(m)) % 2

    def cubic(t):
        return (t & 1) * pairs(t >> 1)

    sign = cubic(a ^ v) ^ cubic(v) if right else cubic(a)
    sign ^= (((a ^ v) & b).bit_count() % 2) ^ pairs(h)
    for j in range(m):
        x0, odd, x1 = [(b >> (2*j+i)) & 1 for i in (0, 1, 2)]
        sign ^= (odd*x0) & (h >> (2*j+int(right)))
        sign ^= ((1-odd)*x1) & (h >> (2*j+int(not right)))
    return sign


def anf(n, f):
    coefficients = set()
    for d in range(4):
        for inds in combinations(range(n), d):
            x = sum(1 << i for i in inds)
            if f(x) ^ value(coefficients, x):
                coefficients.add(x)
    return coefficients


def walsh(a):
    k = 1
    while k < len(a):
        for i in range(0, len(a), k*2):
            for j in range(i, i+k):
                a[j], a[j+k] = a[j]+a[j+k], a[j]-a[j+k]
        k *= 2
    return a


def scramble(n, rng):
    X, Y = [[1 << i for i in range(n)] for _ in range(2)]
    for _ in range(6*n):
        i, j = rng.sample(range(n), 2)
        X[i] ^= X[j]
        Y[j] ^= Y[i]
    assert all((x & y).bit_count() % 2 == (i == j)
               for i, x in enumerate(X) for j, y in enumerate(Y))

    def as_map(rows):
        return lambda x: sum(((x & t).bit_count() % 2) << i for i, t in enumerate(rows))

    return as_map(X), as_map(Y)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    for m in range(1, 10):
        check_histogram(m)
    print("M7 transfer counts agree with complete path histograms through m=9")
    rng = Random(5741)
    for m in (1, 2, 3, 4):
        n = 6*m+2
        shifts = range(1 << (2*m+1)) if m <= 2 else [0, 7, 31, 56]
        signs = []
        for v in shifts:
            L, R = scramble(n, rng)
            u, w = rng.randrange(2), rng.randrange(2)

            def left(x):
                return phase(L(x), m, v, False) ^ u

            def right(y):
                return phase(R(y), m, v, True) ^ w

            F = anf(n, left)
            out = path_overlap(n, F, right(0))
            sign = 1 if out > 0 else -1
            assert out == sign * collision_abs(m)
            assert path_overlap(n, F, 1 ^ right(0)) == -out
            signs.append(sign)
            assert sign == (-1)**(u+w+phase(v, m, 0, False))
            if m <= 2:
                a = walsh([(-1)**left(x) for x in range(1 << n)])
                num = sum(k*(-1)**right(y) for y, k in enumerate(a))
                assert Fraction(num, 1 << (3*n//2)) == out
        print("M7 m", m, "cases", len(signs), "positive", signs.count(1),
              "magnitude", collision_abs(m),
              "full Walsh + sign formula" if m <= 2 else "sign formula + enumerated transitions")


if __name__ == "__main__":
    main()
