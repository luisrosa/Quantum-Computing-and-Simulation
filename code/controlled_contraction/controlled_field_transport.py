#!/usr/bin/env python3
"""Exact terminal from an explicitly verified finite-field transport certificate.

The input chart has 2m binary variables, degree-at-most-two constraints, and
a phase of degree at most four.  The supplied certificate identifies the two
coordinate maps as identity or cubing in an explicitly supplied GF(2^m), m
odd, and supplies a quadratic phase R in their image coordinates.  We verify
field irreducibility, constraint-span equality, and the complete Boolean-ANF
pullback identity.  Then one quadratic Gauss sum evaluates the chart.

No search for hidden coordinates and no generic circuit-equivalence test is
performed.  Enumeration occurs only in run_checks, never in the evaluator.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random

from controlled_cubic import Affine, Poly, add, bits, mul, substitute
from controlled_layered import phase_value, quadratic_bias


def polynomial_remainder(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("a nonzero divisor is required")
    degree = b.bit_length() - 1
    while a and a.bit_length() - 1 >= degree:
        a ^= b << (a.bit_length() - 1 - degree)
    return a


def polynomial_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, polynomial_remainder(a, b)
    return a


def field_multiply(a: int, b: int, modulus: int, m: int) -> int:
    """Polynomial-basis multiplication; caller has verified the modulus."""
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= modulus
    return out


def _prime_divisors(n: int) -> tuple[int, ...]:
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return tuple(result)


def verify_field(m: int, modulus: int) -> None:
    """Rabin irreducibility criterion, verified by binary polynomial arithmetic."""
    if not isinstance(m, int) or m < 1 or not m & 1:
        raise ValueError("cubing certificate requires a positive odd degree")
    if not isinstance(modulus, int) or modulus.bit_length() != m + 1 or not modulus & 1:
        raise ValueError("modulus must be monic of the declared degree with nonzero constant")
    x = polynomial_remainder(2, modulus)
    powers = [x]
    for _ in range(m):
        powers.append(field_multiply(powers[-1], powers[-1], modulus, m))
    if powers[m] != x:
        raise ValueError("modulus is reducible: Frobenius identity failed")
    for p in _prime_divisors(m):
        if polynomial_gcd(modulus, powers[m // p] ^ x) != 1:
            raise ValueError("modulus is reducible: proper subfield factor detected")


def cube_coordinates(m: int, modulus: int, offset: int = 0) -> tuple[Poly, ...]:
    """Construct x -> x^3 as m quadratic Boolean ANFs, without truth tables."""
    squares = [field_multiply(1 << i, 1 << i, modulus, m) for i in range(m)]
    coordinates = [set() for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            coefficient = field_multiply(squares[i], 1 << j, modulus, m)
            if i != j:
                coefficient ^= field_multiply(squares[j], 1 << i, modulus, m)
            monomial = (1 << (offset + i)) | (1 << (offset + j))
            for k in bits(coefficient):
                coordinates[k].add(monomial)
    return tuple(frozenset(p) for p in coordinates)


def map_coordinates(kind: str, m: int, modulus: int, offset: int) -> tuple[Poly, ...]:
    if kind == "identity":
        return tuple(frozenset({1 << (offset + i)}) for i in range(m))
    if kind == "cube":
        return cube_coordinates(m, modulus, offset)
    raise ValueError("map must be identity or cube")


def pullback(p: Poly, images: tuple[Poly, ...]) -> Poly:
    out = frozenset()
    for monomial in p:
        term = frozenset({0})
        for i in bits(monomial):
            term = mul(term, images[i])
        out = add(out, term)
    return out


def _poly_basis(polys):
    pivots = {}
    for p in polys:
        while p:
            pivot = max(p)
            if pivot in pivots:
                p = add(p, pivots[pivot])
            else:
                pivots[pivot] = p
                break
    return pivots


def same_polynomial_span(first: tuple[Poly, ...], second: tuple[Poly, ...]) -> bool:
    """Compare full polynomial spans, including linear terms and constants."""
    basis = _poly_basis(first)
    if len(basis) != len(_poly_basis(second)):
        return False
    for p in second:
        while p:
            pivot = max(p)
            if pivot not in basis:
                return False
            p = add(p, basis[pivot])
    return True


def _validate_poly(p: Poly, n: int, degree: int) -> None:
    if not isinstance(p, frozenset) or any(not isinstance(v, int) or v < 0
                                          or v >= (1 << n) or v.bit_count() > degree
                                          for v in p):
        raise ValueError("invalid explicit Boolean ANF")


def evaluate_transport(*, m: int, modulus: int, constraints: tuple[Poly, ...],
                       phase: Poly, image_phase: Poly, shift: int,
                       kappa: Fraction = Fraction(1), left_map: str = "cube",
                       right_map: str = "cube") -> dict:
    """Verify a supplied transport certificate and return the exact scalar.

    The represented chart is kappa * sum_(x,y) (-1)^phase(x,y) times all
    constraint indicators.  Its constraint span must equal the span of
    G_i(x)+H_i(y)+shift_i, and phase must equal image_phase(G(x),H(y)).
    A failed certificate raises ValueError and provides no answer.
    """
    verify_field(m, modulus)
    if not isinstance(shift, int) or shift < 0 or shift >= (1 << m):
        raise ValueError("shift does not fit the field register")
    if not isinstance(kappa, (int, Fraction)):
        raise ValueError("the exact scalar must be rational")
    kappa = Fraction(kappa)
    for q in constraints:
        _validate_poly(q, 2 * m, 2)
    _validate_poly(phase, 2 * m, 4)
    _validate_poly(image_phase, 2 * m, 2)
    left = map_coordinates(left_map, m, modulus, 0)
    right = map_coordinates(right_map, m, modulus, m)
    canonical_tests = tuple(add(left[i], right[i], frozenset({0}) if shift >> i & 1
                                else frozenset()) for i in range(m))
    if not same_polynomial_span(canonical_tests, constraints):
        raise ValueError("constraint span does not match the declared field relation")
    if pullback(image_phase, left + right) != phase:
        raise ValueError("the supplied image phase does not pull back to the chart phase")
    images = ([Affine(1 << i) for i in range(m)]
              + [Affine(1 << i, (shift >> i) & 1) for i in range(m)])
    residual = substitute(image_phase, images)
    value = kappa * (1 << m) * quadratic_bias(residual, m)
    return {"value": value, "gauss_calls": 1, "m": m,
            "constraint_rows": len(constraints), "phase_terms": len(phase),
            "residual_phase": residual, "normalization": kappa * (1 << m),
            "certificate": "verified field, polynomial span, and complete pullback identity"}


def _brute(phase, constraints, n, kappa):
    return kappa * sum(1 - 2 * phase_value(phase, z) for z in range(1 << n)
                       if all(not phase_value(q, z) for q in constraints))


def run_checks(output: Path | None = None) -> dict:
    rng = random.Random(173205)
    cases = 0
    last_args = None
    for m, modulus in ((3, 0b1011), (5, 0b100101)):
        verify_field(m, modulus)
        for left_map in ("identity", "cube"):
            for right_map in ("identity", "cube"):
                left = map_coordinates(left_map, m, modulus, 0)
                right = map_coordinates(right_map, m, modulus, m)
                for _ in range(6):
                    shift = rng.randrange(1 << m)
                    terms = [0] + [1 << i for i in range(2*m)]
                    terms += [(1 << i) | (1 << j) for i, j in combinations(range(2*m), 2)]
                    R = frozenset(v for v in terms if not rng.randrange(4))
                    Q = pullback(R, left + right)
                    constraints = [add(left[i], right[i], frozenset({0})
                                       if shift >> i & 1 else frozenset()) for i in range(m)]
                    for _ in range(3*m):
                        i, j = rng.sample(range(m), 2)
                        constraints[i] = add(constraints[i], constraints[j])
                    constraints += [add(constraints[0], constraints[1]), frozenset()]
                    kappa = Fraction(rng.choice([-3, -1, 1, 5]), 1 << m)
                    args = dict(m=m, modulus=modulus, constraints=tuple(constraints),
                                phase=Q, image_phase=R, shift=shift, kappa=kappa,
                                left_map=left_map, right_map=right_map)
                    answer = evaluate_transport(**args)
                    assert answer["value"] == _brute(Q, constraints, 2*m, kappa)
                    assert answer["gauss_calls"] == 1
                    last_args = args
                    cases += 1
    invalid = []
    for change in (dict(m=4), dict(modulus=(1 << 5) | 1),
                   dict(phase=add(last_args["phase"], frozenset({0}))),
                   dict(constraints=(frozenset({0}),)), dict(left_map="unknown")):
        args = dict(last_args)
        args.update(change)
        try:
            evaluate_transport(**args)
        except ValueError:
            invalid.append(True)
        else:
            raise AssertionError("an invalid certificate was accepted")
    m, modulus, shift = 31, (1 << 31) | (1 << 3) | 1, 1
    left, right = cube_coordinates(m, modulus), cube_coordinates(m, modulus, m)
    R = frozenset({1 | (1 << m)})  # u_0 v_0, zero on v=u+1.
    Q = pullback(R, left + right)
    constraints = tuple(add(left[i], right[i], frozenset({0})
                            if shift >> i & 1 else frozenset()) for i in range(m))
    large = evaluate_transport(m=m, modulus=modulus, constraints=constraints,
                               phase=Q, image_phase=R, shift=shift,
                               kappa=Fraction(1, 1 << m))
    assert large["value"] == 1 and large["residual_phase"] == frozenset()
    report = {"status": "all exact checks passed", "small_brute_force_cases": cases,
              "rejected_invalid_certificates": len(invalid),
              "symbolic_m31": {"binary_variables": 2*m, "constraints": m,
                               "phase_terms": len(Q), "gauss_calls": 1,
                               "value": str(large["value"]),
                               "brute_force_enumeration": False}}
    if output is not None:
        output.write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not args.self_test:
        parser.error("use --self-test or import evaluate_transport")
    print(json.dumps(run_checks(args.output), indent=2))
