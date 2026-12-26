"""Finite checks for the discrete mixer calibration bound. Python 3.10+, standard library.

All recursive bounds and worst sign choices use integers in units of the
postulated epsilon. The power-law example also has a floating point check.
"""
from fractions import Fraction
from math import isclose, isqrt, log2
from random import Random


def check(depth=24):
    # U[n] bounds the absolute error after multiplying by 2^t/epsilon.
    previous = [0, 0]
    probes = 0
    worst = Fraction()
    for t in range(1, depth + 1):
        now = [0, previous[1] + 1]
        for n in range(1, isqrt(1 << t) + 1):
            a, b, d = (n + 1)//2, n//2, n % 2
            assert a + b == n and a - b == d
            assert 2*(a*a + b*b) == n*n + d <= (1 << t)
            if n > 1:
                now.append(2*(previous[a]+previous[b]) + d*now[1] + n*n + d)
            assert now[n] <= t*(2*n*n - n)
            worst = max(worst, Fraction(now[n], t*n*n))
            probes += 4
        previous = now
    print(f'{probes} phase-labelled lattice tests through depth {depth}.')
    print('Maximum propagated bound divided by t times energy:', worst)


def examples():
    rng = Random(20261226)
    checks = 0
    for eps in (0.01, 0.05, 0.25, 0.5):
        alpha = -log2(1-eps)
        rate = lambda energy: energy**(1+alpha)
        for _ in range(1000):
            energy, u, v = rng.random(), rng.random(), rng.random()
            total = lambda x: rate(energy*x)+rate(energy*(1-x))
            assert abs(total(u)-total(v)) <= eps*energy+1e-15
            checks += 1
        # H^2 diag(1,1,1,-1) H^2 on the all-zero basis address.
        sums = [sum((-1)**((x==3) + (x & y).bit_count())
                    for x in range(4)) for y in range(4)]
        assert all(abs(v) == 2 for v in sums)
        for m in range(1, 21):
            branch0 = rate(.5)
            branch1 = (4**m) * rate(.5/4**m)
            w = (1-eps)**(2*m)
            assert isclose(branch0/(branch0+branch1) - .5, (1-w)/(2*(1+w)),
                           rel_tol=1.e-12, abs_tol=1.e-14)
    print(f'{checks} lossless split comparisons and 80 selector examples passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
    examples()
