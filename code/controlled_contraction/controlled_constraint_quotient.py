#!/usr/bin/env python3
"""One-shot exact constrained Gaussian quotient.

Input: kappa * sum_x (-1)^phase(x) product_i 1[constraints_i(x)=0],
with quadratic phase and quadratic tests. The common polar radical of the
TESTS is eliminated without requiring it to be radical for the phase.
Output: a degree-at-most-four phase, quadratic tests, and the exact factor
2^(d-b-r/2), on n-d variables. This is not blindly iterable on quartic input.

Accepts any chart with fields n, phase, constraints, kappa, including
controlled_constraints.QuadraticConstraintChart. No source module is modified.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import random

from controlled_cubic import Affine, Poly, add, bits, gf2_rank, mul, quadratic_rank, substitute
from controlled_layered import affine_solution


def value(p: Poly, x: int) -> int:
    return sum((x & m) == m for m in p) & 1


def check_poly(p: Poly, n: int, degree: int) -> None:
    if any(not isinstance(m, int) or m < 0 or m.bit_length() > n
           or m.bit_count() > degree for m in p):
        raise ValueError("polynomial has an invalid mask or degree")


def polar_rows(p: Poly, n: int) -> tuple[int, ...]:
    rows = [0] * n
    for m in p:
        if m.bit_count() == 2:
            i, j = tuple(bits(m))
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return tuple(rows)


def linear_combination(columns, coefficients: int) -> int:
    result = 0
    for j in bits(coefficients):
        result ^= columns[j]
    return result


def affine_images(n: int, columns, offset: int = 0) -> tuple[Affine, ...]:
    return tuple(Affine(sum(((v >> i) & 1) << j for j, v in enumerate(columns)),
                        (offset >> i) & 1)
                 for i in range(n))


def polynomial_substitute(p: Poly, images: tuple[Poly, ...]) -> Poly:
    """Substitute arbitrary explicit polynomial images in Boolean ANF."""
    out = frozenset()
    for monomial in p:
        term = frozenset({0})
        for i in bits(monomial):
            term = mul(term, images[i])
        out = add(out, term)
    return out


@dataclass(frozen=True)
class ConstraintPolynomialChart:
    """Output type; the input validator separately requires phase degree <=2."""
    n: int
    phase: Poly
    constraints: tuple[Poly, ...]
    kappa: Fraction = Fraction(1)

    def validate(self) -> None:
        if not isinstance(self.n, int) or self.n < 0:
            raise ValueError("dimension must be a nonnegative integer")
        if not isinstance(self.kappa, (int, Fraction)):
            raise ValueError("normalization must be exact rational")
        check_poly(self.phase, self.n, 4)
        for q in self.constraints:
            check_poly(q, self.n, 2)

    def direct_sum(self, max_n: int = 18) -> Fraction:
        """Diagnostic only; never called by the symbolic quotient."""
        self.validate()
        if self.n > max_n:
            raise ValueError("diagnostic enumeration exceeds its dimension cap")
        total = sum(1 - 2 * value(self.phase, x)
                    for x in range(1 << self.n)
                    if not any(value(q, x) for q in self.constraints))
        return Fraction(self.kappa) * total


@dataclass(frozen=True)
class QuotientWitness:
    original_n: int
    original_tests: int
    d: int
    b: int
    r: int
    c: int  # No post-quotient affine saturation is claimed here; c is zero.
    radical_columns: tuple[int, ...]
    quotient_columns: tuple[int, ...]
    response_rows: tuple[int, ...]
    section_rows: tuple[int, ...]
    kernel_columns: tuple[int, ...]
    compatibility_combinations: tuple[int, ...]
    gaussian_pairs: tuple[tuple[int, int], ...]
    radical_tests: tuple[Poly, ...]
    prefactor_exponent: int


def _input(chart) -> ConstraintPolynomialChart:
    if not isinstance(chart.kappa, (int, Fraction)):
        raise ValueError("input normalization must be an exact integer or Fraction")
    copy = ConstraintPolynomialChart(chart.n, frozenset(chart.phase),
                                    tuple(frozenset(q) for q in chart.constraints),
                                    Fraction(chart.kappa))
    copy.validate()
    check_poly(copy.phase, copy.n, 2)
    return copy


def _internal_shape(p: Poly, external_n: int, internal_n: int) -> None:
    mask = ((1 << internal_n) - 1) << external_n
    for m in p:
        internal = m & mask
        external = m ^ internal
        if internal.bit_count() > 2:
            raise ArithmeticError("the internal phase is not quadratic")
        if internal.bit_count() == 2 and external:
            raise ArithmeticError("the internal polarization is not constant")
        if internal.bit_count() == 1 and external.bit_count() > 2:
            raise ArithmeticError("an internal character has degree above two")
        if not internal and external.bit_count() > 4:
            raise ArithmeticError("the quotient phase exceeded degree four")


def _sum_internal(p: Poly, external_n: int, internal_n: int
                  ) -> tuple[Poly, tuple[Poly, ...], tuple[tuple[int, int], ...]]:
    """Constant-polarization pair elimination, then symbolic radical tests."""
    internal_mask = ((1 << internal_n) - 1) << external_n
    active = internal_mask
    pivots = []
    _internal_shape(p, external_n, internal_n)
    while True:
        edge = next((m for m in sorted(p)
                     if m.bit_count() == 2 and m & internal_mask == m), None)
        if edge is None:
            break
        i, j = tuple(bits(edge))
        ib, jb = 1 << i, 1 << j
        if edge & active != edge:
            raise ArithmeticError("an eliminated internal variable reappeared")
        a = frozenset(m ^ ib for m in p if m & ib and not m & jb)
        b = frozenset(m ^ jb for m in p if m & jb and not m & ib)
        rest = frozenset(m for m in p if not m & edge)
        p = add(rest, mul(a, b))
        active ^= edge
        pivots.append((i - external_n, j - external_n))
        _internal_shape(p, external_n, internal_n)
    tests = []
    for i in bits(active):
        bit = 1 << i
        coefficient = frozenset(m ^ bit for m in p if m & bit)
        if any(m & internal_mask for m in coefficient):
            raise ArithmeticError("uneliminated internal quadratic coupling")
        check_poly(coefficient, external_n, 2)
        tests.append(coefficient)
    phase = frozenset(m for m in p if not m & internal_mask)
    check_poly(phase, external_n, 4)
    return phase, tuple(tests), tuple(pivots)


def constrained_gaussian_quotient(chart) -> tuple[ConstraintPolynomialChart, QuotientWitness]:
    """Construct the exact one-shot quotient; no bit-assignment enumeration."""
    source = _input(chart)
    n, tests = source.n, source.constraints
    m = len(tests)
    radical_system = tuple(Affine(row)
                           for q in tests for row in polar_rows(q, n))
    radical_solution = affine_solution(radical_system, n)
    if radical_solution is None:
        raise ArithmeticError("homogeneous common-radical system is inconsistent")
    _, radical, _ = radical_solution
    d = len(radical)
    spanning = list(radical)
    quotient = []
    for i in range(n):
        if gf2_rank(spanning + [1 << i]) > len(spanning):
            spanning.append(1 << i)
            quotient.append(1 << i)
    quotient = tuple(quotient)
    ny = len(quotient)
    assert ny == n - d

    L = tuple(sum((value(q, v) ^ value(q, 0)) << j
                  for j, v in enumerate(radical)) for q in tests)
    kernel_solution = affine_solution(tuple(Affine(row) for row in L), d)
    if kernel_solution is None:
        raise ArithmeticError("homogeneous response-kernel system is inconsistent")
    _, kernel, b = kernel_solution
    h = len(kernel)
    assert h == d - b
    columns = tuple(sum(((row >> j) & 1) << i for i, row in enumerate(L))
                    for j in range(d))

    # Select independent image columns. Their dual coordinate functionals
    # extend a right inverse from im(L) to the whole test-coordinate space.
    image_basis = []
    response_pivots = []
    for j, column in enumerate(columns):
        if gf2_rank(image_basis + [column]) > len(image_basis):
            image_basis.append(column)
            response_pivots.append(j)
    assert len(image_basis) == b
    section_rows = [0] * d
    for p, coordinate in enumerate(response_pivots):
        dual = affine_solution(tuple(Affine(column, int(j == p))
                                     for j, column in enumerate(image_basis)), m)
        if dual is None:
            raise ArithmeticError("independent image basis has no dual functionals")
        section_rows[coordinate] = dual[0]
    section_rows = tuple(section_rows)
    for column in image_basis:
        representative = sum(((row & column).bit_count() & 1) << j
                             for j, row in enumerate(section_rows))
        assert sum(((row & representative).bit_count() & 1) << i
                   for i, row in enumerate(L)) == column

    left_kernel = affine_solution(tuple(Affine(column) for column in columns), m)
    if left_kernel is None:
        raise ArithmeticError("homogeneous compatibility system is inconsistent")
    compatibility = left_kernel[1]
    assert len(compatibility) == m - b
    y_images = affine_images(n, quotient)
    tests_y = tuple(substitute(q, list(y_images)) for q in tests)
    compatible_tests = tuple(add(*(tests_y[i] for i in bits(v)))
                             for v in compatibility)
    section_polys = tuple(add(*(tests_y[i] for i in bits(row)))
                          for row in section_rows)
    original_kernel = tuple(linear_combination(radical, v) for v in kernel)

    images = []
    for i in range(n):
        origin = y_images[i].polynomial()
        for j, column in enumerate(radical):
            if (column >> i) & 1:
                origin = add(origin, section_polys[j])
        free = frozenset(1 << (ny + j) for j, column in enumerate(original_kernel)
                         if (column >> i) & 1)
        images.append(add(origin, free))
    substituted = polynomial_substitute(source.phase, tuple(images))
    phase, radical_tests, pivots = _sum_internal(substituted, ny, h)
    r = 2 * len(pivots)
    internal_only = substitute(source.phase, list(affine_images(n, original_kernel)))
    assert quadratic_rank(internal_only, h) == r
    exponent = d - b - r // 2
    assert exponent >= 0
    # Keep nonzero tests, including constant one. Do not claim nonlinear
    # logical closure or silently discard an inconsistency certificate.
    output_tests = tuple(dict.fromkeys(q for q in compatible_tests + radical_tests if q))
    out = ConstraintPolynomialChart(ny, phase, output_tests,
                                   source.kappa * (1 << exponent))
    out.validate()
    witness = QuotientWitness(n, m, d, b, r, 0, tuple(radical), quotient, L,
                              section_rows, tuple(kernel), tuple(compatibility),
                              pivots, radical_tests, exponent)
    return out, witness


def verify_quotient(source, output: ConstraintPolynomialChart, witness: QuotientWitness) -> bool:
    """Replay the deterministic polynomial symbolic construction."""
    expected, proof = constrained_gaussian_quotient(source)
    if output != expected or witness != proof:
        raise ValueError("constrained Gaussian quotient certificate does not replay")
    return True


def _fiber_check(source: ConstraintPolynomialChart, out: ConstraintPolynomialChart,
                 proof: QuotientWitness) -> None:
    """Independent exponential diagnostic, used only in the small check suite."""
    for y in range(1 << out.n):
        base = linear_combination(proof.quotient_columns, y)
        total = 0
        for r in range(1 << proof.d):
            x = base ^ linear_combination(proof.radical_columns, r)
            if not any(value(q, x) for q in source.constraints):
                total += 1 - 2 * value(source.phase, x)
        actual = source.kappa * total
        claimed = out.kappa * (1 - 2 * value(out.phase, y))
        if any(value(q, y) for q in out.constraints):
            claimed = Fraction(0)
        assert actual == claimed


def _random_basis(rng: random.Random, n: int) -> list[int]:
    basis = []
    while len(basis) < n:
        v = rng.randrange(1, 1 << n)
        if gf2_rank(basis + [v]) > len(basis):
            basis.append(v)
    return basis


def run_checks() -> dict:
    # Graph substitution creates a genuine quartic phase with no free kernel.
    quartic = ConstraintPolynomialChart(6, frozenset({48}),
                                       (frozenset({16, 3}), frozenset({32, 12})))
    quartic_out, quartic_proof = constrained_gaussian_quotient(quartic)
    assert quartic_out.n == 4 and quartic_out.phase == frozenset({15})
    assert quartic_out.kappa == 1 and not quartic_out.constraints
    assert quartic.direct_sum() == quartic_out.direct_sum() == 14
    assert (quartic_proof.d, quartic_proof.b, quartic_proof.r) == (2, 2, 0)

    # A free internal radical creates a new quadratic compatibility test.
    radical = ConstraintPolynomialChart(4, frozenset({12}), (frozenset({4, 3}),))
    radical_out, radical_proof = constrained_gaussian_quotient(radical)
    assert radical_out.kappa == 2 and radical_out.constraints == (frozenset({3}),)
    assert radical.direct_sum() == radical_out.direct_sum() == 6
    assert (radical_proof.d, radical_proof.b, radical_proof.r) == (2, 1, 0)

    # A nondegenerate internal pair contributes the correct square-root factor.
    paired = ConstraintPolynomialChart(5, frozenset({24}), (frozenset({4, 3}),))
    paired_out, paired_proof = constrained_gaussian_quotient(paired)
    assert (paired_proof.d, paired_proof.b, paired_proof.r) == (3, 1, 2)
    assert paired_out.kappa == 2 and paired_out.n == 2
    assert paired.direct_sum() == paired_out.direct_sum() == 8

    constants = [
        ConstraintPolynomialChart(3, frozenset({4}), (frozenset({4, 3, 0}),)),
        ConstraintPolynomialChart(3, frozenset(),
                                 (frozenset({4, 3}), frozenset({4, 3, 0}))),
        ConstraintPolynomialChart(0, frozenset({0}), (), Fraction(3, 7)),
        ConstraintPolynomialChart(2, frozenset({1}), ()),
        ConstraintPolynomialChart(2, frozenset({3}), ()),
        ConstraintPolynomialChart(2, frozenset(), (frozenset({3}),)),
        ConstraintPolynomialChart(0, frozenset(), (frozenset({0}),)),
    ]
    for chart in constants:
        out, proof = constrained_gaussian_quotient(chart)
        assert chart.direct_sum() == out.direct_sum()
        _fiber_check(chart, out, proof)
        verify_quotient(chart, out, proof)

    rng = random.Random(20261209)
    random_cases = 180
    nontrivial = quartic_cases = internal_pair_cases = 0
    signatures: dict[str, int] = {}
    for _ in range(random_cases):
        external = rng.randrange(0, 5)
        radial = rng.randrange(0, 5)
        n = external + radial
        count = rng.randrange(0, 6)
        allowable = [0] + [1 << i for i in range(n)]
        allowable += [(1 << i) | (1 << j)
                      for i in range(external) for j in range(i + 1, external)]
        tests = tuple(frozenset(m for m in allowable if rng.randrange(2))
                      for _ in range(count))
        q_terms = [0] + [1 << i for i in range(n)]
        q_terms += [(1 << i) | (1 << j) for i in range(n) for j in range(i + 1, n)]
        q = frozenset(m for m in q_terms if rng.randrange(2))
        if n:
            rows = _random_basis(rng, n)
            change = [Affine(row, rng.randrange(2)) for row in rows]
            q = substitute(q, change)
            tests = tuple(substitute(p, change) for p in tests)
        chart = ConstraintPolynomialChart(n, q, tests, Fraction(rng.choice((-5, -1, 1, 3)), 8))
        out, proof = constrained_gaussian_quotient(chart)
        assert chart.direct_sum() == out.direct_sum()
        _fiber_check(chart, out, proof)
        verify_quotient(chart, out, proof)
        nontrivial += proof.d > 0
        quartic_cases += any(m.bit_count() == 4 for m in out.phase)
        internal_pair_cases += proof.r > 0
        key = f"d={proof.d},b={proof.b},r={proof.r}"
        signatures[key] = signatures.get(key, 0) + 1
    try:
        constrained_gaussian_quotient(ConstraintPolynomialChart(4, frozenset({15}), ()))
    except ValueError:
        quartic_input_rejected = True
    else:
        raise AssertionError("quartic input must not be accepted as an iterable quadratic step")
    return {
        "quartic_graph_example": {"d": 2, "b": 2, "r": 0, "output_degree": 4, "value": "14"},
        "new_quadratic_radical_test_example": {"d": 2, "b": 1, "r": 0, "value": "6"},
        "internal_pair_example": {"d": 3, "b": 1, "r": 2, "value": "8"},
        "constant_zero_null_kernel_cases": len(constants),
        "random_affine_scrambled_quadratic_cases": random_cases,
        "random_cases_with_positive_radical_dimension": nontrivial,
        "random_cases_producing_quartic_phase": quartic_cases,
        "random_cases_with_internal_pairs": internal_pair_cases,
        "random_dimension_rank_signatures": dict(sorted(signatures.items())),
        "independent_fiberwise_exact_checks": len(constants) + random_cases,
        "quartic_input_rejected": quartic_input_rejected,
        "scope": "Polynomial symbolic one-shot quotient; no PRG or universal efficient readout claim."
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not args.check:
        parser.error("use --check to run the finite exact diagnostics")
    report = json.dumps(run_checks(), indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
