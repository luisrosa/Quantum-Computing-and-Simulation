#!/usr/bin/env python3
"""Focused exact checks for the dual expansion of quadratic constraints.

Diagnostics, not the production constraint evaluator.  The rank-two terminal
uses affine solves and exact Gauss sums; brute enumeration is test-only.
"""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random

from controlled_cubic import Affine, add, bits, gf2_rank, mul, substitute
from controlled_layered import affine_solution, phase_value, quadratic_bias


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return tuple(pivots.values())


def packed(p, n):
    return sum((1 << k) for k, (i, j) in enumerate(combinations(range(n), 2))
               if ((1 << i) | (1 << j)) in p)


def matrix_rows(code, n):
    rows = [0] * n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if code >> k & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return rows


def matrix_rank(code, n):
    return gf2_rank(matrix_rows(code, n))


def rank_two_selectors(codes, n):
    """Recognize the entire rank-at-most-two space from basis/pair tests."""
    codes = basis(codes)
    if any(matrix_rank(c, n) > 2 for c in codes):
        return None
    if any(matrix_rank(a ^ b, n) > 2 for a, b in combinations(codes, 2)):
        return None
    if not codes:
        return ()
    planes = [basis(matrix_rows(c, n)) for c in codes]
    assert all(len(p) == 2 for p in planes)
    common = set((planes[0][0], planes[0][1], planes[0][0] ^ planes[0][1]))
    for a, b in planes[1:]:
        common.intersection_update((a, b, a ^ b))
    if common:
        return (min(common),)
    span = basis([row for plane in planes for row in plane])
    assert len(span) == 3
    return span[:2]


def images_of_solution(solution, n):
    offset, directions, _ = solution
    return [Affine(sum(1 << j for j, v in enumerate(directions) if v >> i & 1),
                   (offset >> i) & 1) for i in range(n)]


def rank_two_terminal(Q, tests, n, kappa=Fraction(1)):
    selectors = rank_two_selectors([packed(q, n) for q in tests], n)
    if selectors is None:
        return None
    value, calls = Fraction(0), 0
    for label in range(1 << len(selectors)):
        sol = affine_solution(tuple(Affine(a, (label >> j) & 1)
                                    for j, a in enumerate(selectors)), n)
        assert sol is not None
        images = images_of_solution(sol, n)
        d = len(sol[1])
        restricted = [substitute(q, images) for q in tests]
        assert all(all(m.bit_count() <= 1 for m in q) for q in restricted)
        equations = tuple(Affine(sum(m for m in q if m), int(0 in q))
                          for q in restricted)
        final = affine_solution(equations, d)
        if final is None:
            continue
        q_final = substitute(substitute(Q, images), images_of_solution(final, d))
        free = len(final[1])
        value += kappa * (1 << free) * quadratic_bias(q_final, free)
        calls += 1
    return value, calls


def brute(Q, tests, n, kappa):
    return kappa * sum(1 - 2 * phase_value(Q, x) for x in range(1 << n)
                       if all(not phase_value(q, x) for q in tests))


def random_quadratic(rng, n):
    terms = [0] + [1 << i for i in range(n)]
    terms += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    return frozenset(m for m in terms if rng.randrange(2))


def gf_mul(a, b, modulus, m):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= modulus
    return result


def gf_trace(a, modulus, m):
    value, power = 0, a
    for _ in range(m):
        value ^= power
        power = gf_mul(power, power, modulus, m)
    assert value in (0, 1)
    return value


def run_checks():
    rng = random.Random(314159)
    rank_two_codes = [c for c in range(1, 64) if matrix_rank(c, 4) == 2]
    classified = 0
    for triple in combinations(rank_two_codes, 3):
        answer = rank_two_selectors(triple, 4)
        actual = all(matrix_rank((triple[0] if s & 1 else 0)
                                 ^ (triple[1] if s & 2 else 0)
                                 ^ (triple[2] if s & 4 else 0), 4) <= 2
                     for s in range(8))
        assert (answer is not None) == actual
        classified += 1

    terminal_cases, max_calls = 0, 0
    for case in range(240):
        n = rng.randrange(3, 9)
        coordinates = []
        while len(coordinates) < n:
            candidate = rng.randrange(1, 1 << n)
            if gf2_rank(coordinates + [candidate]) > len(coordinates):
                coordinates.append(candidate)
        linear = [Affine(a, rng.randrange(2)).polynomial() for a in coordinates]
        if case % 2:
            generators = [mul(linear[0], linear[i]) for i in range(1, n)]
        else:
            generators = [mul(linear[i], linear[j]) for i, j in combinations(range(3), 2)]
        tests = []
        for _ in range(rng.randrange(1, 10)):
            q = frozenset()
            for g in generators:
                if rng.randrange(2):
                    q = add(q, g)
            q = add(q, Affine(rng.randrange(1 << n), rng.randrange(2)).polynomial())
            tests.append(q)
        Q = random_quadratic(rng, n)
        kappa = Fraction(rng.choice([-3, -1, 1, 5]), 1 << rng.randrange(n + 1))
        result = rank_two_terminal(Q, tests, n, kappa)
        assert result is not None and result[0] == brute(Q, tests, n, kappa)
        assert result[1] <= 4
        terminal_cases += 1
        max_calls = max(max_calls, result[1])

    stress = []
    for k in range(1, 9):
        n = 6 * k
        z = range(0, 2 * k)
        w = range(2 * k, 4 * k)
        p = range(4 * k, 6 * k)
        qw = frozenset((1 << w[2*j]) | (1 << w[2*j+1]) for j in range(k))
        qp = frozenset((1 << p[2*j]) | (1 << p[2*j+1]) for j in range(k))
        pw = frozenset((1 << p[j]) | (1 << w[j]) for j in range(2*k))
        zp = frozenset(((1 << z[2*j]) | (1 << p[2*j+1])) for j in range(k))
        zp = add(zp, frozenset(((1 << z[2*j+1]) | (1 << p[2*j])) for j in range(k)))
        Q0, test = add(qw, pw), add(qp, zp, frozenset({0}))
        Q1 = add(Q0, test)
        b0, b1 = quadratic_bias(Q0, n), quadratic_bias(Q1, n)
        assert matrix_rank(packed(Q0, n), n) == 4*k
        assert matrix_rank(packed(Q1, n), n) == 6*k
        assert b0 == Fraction(1, 1 << (2*k))
        assert b1 == -Fraction(1, 1 << (3*k))
        E = (1 << (2*k-1)) * (b0 + b1)
        assert E == Fraction(1, 2) * (1 - Fraction(1, 1 << k))
        stress.append({"k": k, "ranks": [4*k, 6*k], "value": str(E)})

    gold = []
    for m, modulus in ((5, 0b100101), (7, 0b10000011)):
        cube = [gf_mul(gf_mul(x, x, modulus, m), x, modulus, m) for x in range(1 << m)]
        assert len(set(cube)) == (1 << m)
        ranks = set()
        for lam in range(1, 1 << m):
            def f(x):
                return gf_trace(gf_mul(lam, cube[x], modulus, m), modulus, m)
            q = frozenset([1 << i for i in range(m) if f(1 << i)]
                          + [(1 << i) | (1 << j) for i, j in combinations(range(m), 2)
                             if f((1 << i) | (1 << j)) ^ f(1 << i) ^ f(1 << j)])
            assert all(phase_value(q, x) == f(x) for x in range(1 << m))
            ranks.add(matrix_rank(packed(q, m), m))
            assert quadratic_bias(q, m) == 0
        assert ranks == {m - 1}
        gold.append({"m": m, "nonzero_characters": (1 << m)-1,
                     "individual_rank": m-1, "all_biases_zero": True})

    report = {"rank_two_triples_exhaustive_n4": classified,
              "random_affine_rotated_terminal_cases": terminal_cases,
              "maximum_gauss_calls": max_calls,
              "normalized_circuit_stress": stress, "gold": gold,
              "status": "all exact checks passed"}
    return report


if __name__ == "__main__":
    print(json.dumps(run_checks(), indent=2))
