#!/usr/bin/env python3
"""Bounded exhaustive and scalable symbolic checks for open Gaussian kernels."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random

from controlled_cubic import Affine, add, bits
from controlled_gaussian_kernels import (
    GaussianChart, BoundaryKernel, canonical_key, equivalent, normalize_kernel, sew,
)


def phase_value(p, x):
    return sum((x & monomial) == monomial for monomial in p) & 1


def direct_boundary(chart, u):
    if chart.internal_bits + chart.boundary_bits > 10:
        raise ValueError("diagnostic internal enumeration is capped")
    return chart.kappa * sum(1 - 2 * phase_value(chart.phase, z | (u << chart.internal_bits))
                            for z in range(1 << chart.internal_bits)
                            if all(not eq.value(z | (u << chart.internal_bits))
                                   for eq in chart.equations))


def random_phase(rng, n):
    monomials = [0] + [1 << i for i in range(n)]
    monomials += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    return frozenset(m for m in monomials if rng.randrange(2))


def check_table(chart):
    normalized, witness = normalize_kernel(chart)
    for u in range(1 << chart.boundary_bits):
        assert normalized.value(u) == direct_boundary(chart, u)
    assert witness["enumerated_assignments"] == 0
    assert witness["scalar_power"] == (
        chart.internal_bits - witness["affine_internal_rank"]
        - witness["restricted_quadratic_rank"] // 2
    )
    return normalized, witness, 1 << chart.boundary_bits


def insert_bits(seam, retained, seam_indices, kept_indices):
    return sum(((seam >> j) & 1) << i for j, i in enumerate(seam_indices)) | sum(
        ((retained >> j) & 1) << i for j, i in enumerate(kept_indices))


def direct_sew(left, right, ls, rs, nu, rows=None, shift=0):
    m = len(ls)
    rows = tuple(1 << j for j in range(m)) if rows is None else rows
    lk = tuple(i for i in range(left.boundary_bits) if i not in ls)
    rk = tuple(i for i in range(right.boundary_bits) if i not in rs)
    values = []
    for boundary in range(1 << (len(lk) + len(rk))):
        lv = boundary & ((1 << len(lk)) - 1)
        rv = boundary >> len(lk)
        value = Fraction(0)
        for seam in range(1 << m):
            moved = shift ^ sum(((row & seam).bit_count() & 1) << j
                                for j, row in enumerate(rows))
            x = insert_bits(seam, lv, ls, lk)
            y = insert_bits(moved, rv, rs, rk)
            value += left.value(x) * right.value(y)
        values.append(nu * value)
    return values


def must_reject(operation):
    try:
        operation()
    except (TypeError, ValueError):
        return True
    raise AssertionError("invalid data were accepted")


def run_checks():
    rng = random.Random(20261212)
    normalizations = boundary_comparisons = 0
    pair_cases = radical_cases = zero_cases = affine_rank_cases = 0
    for trial in range(180):
        s, b = rng.randrange(5), rng.randrange(5)
        n = s + b
        phase = random_phase(rng, n)
        equations = tuple(Affine(rng.randrange(1 << n), rng.randrange(2))
                          for _ in range(rng.randrange(n + 2)))
        chart = GaussianChart(s, b, phase, equations,
                              Fraction(rng.choice([-3, -1, 0, 1, 5]), 1 << rng.randrange(4)))
        out, witness, compared = check_table(chart)
        normalizations += 1
        boundary_comparisons += compared
        pair_cases += witness["restricted_quadratic_rank"] > 0
        radical_cases += witness["radical_internal_bits"] > 0
        zero_cases += not out.kappa
        affine_rank_cases += witness["affine_internal_rank"] > 0

    # Retain exact constants, projected support, radical characters, and zero cases.
    explicit = [
        GaussianChart(1, 1, frozenset({3})),
        GaussianChart(2, 2, frozenset({3, 1 | 4, 2 | 8})),
        GaussianChart(2, 1, frozenset({3}), (Affine(1 | 4),)),
        GaussianChart(1, 1, frozenset({0, 1}), (Affine(1 | 2, 1),)),
        GaussianChart(1, 0, frozenset(), (Affine(1), Affine(1, 1))),
        GaussianChart(0, 0, frozenset({0}), (), Fraction(3, 7)),
        GaussianChart(0, 0, frozenset(), (Affine(0, 1),)),
        GaussianChart(0, 2, frozenset({3, 0}), (Affine(3, 1),), Fraction(-7, 3)),
    ]
    for chart in explicit:
        _, _, compared = check_table(chart)
        boundary_comparisons += compared
    radical, radical_witness = normalize_kernel(explicit[0])
    assert radical.kappa == 2 and radical.support == (Affine(1),)
    pair, pair_witness = normalize_kernel(explicit[1])
    assert pair.kappa == 2 and pair.phase == frozenset({3}) and not pair.support
    constrained, _ = normalize_kernel(explicit[2])
    assert constrained.kappa == 2 and constrained.support == (Affine(1),)

    # Unnormalized Hadamards with an explicit 1/2 sewing factor compose to I.
    hadamard = BoundaryKernel(2, frozenset({3}))
    identity, identity_witness = sew(hadamard, hadamard, (1,), (0,), nu=Fraction(1, 2))
    assert identity.kappa == 1 and identity.support == (Affine(3),)
    assert all(identity.value(x | (z << 1)) == int(x == z) for x in range(2) for z in range(2))

    sewing_cases = sewing_boundary_comparisons = 0
    for trial in range(48):
        left = BoundaryKernel(3, random_phase(rng, 3),
                              tuple(Affine(rng.randrange(8), rng.randrange(2)) for _ in range(trial % 3)),
                              Fraction(rng.choice([-3, -1, 1, 5]), 4))
        right = BoundaryKernel(3, random_phase(rng, 3),
                               tuple(Affine(rng.randrange(8), rng.randrange(2)) for _ in range((trial + 1) % 3)),
                               Fraction(rng.choice([-3, -1, 1, 5]), 2))
        ls, rs = (2, 0), (1, 2)
        rows = (1, 3) if trial % 2 else (2, 1)
        shift = trial % 4
        nu = Fraction(-1 if trial % 2 else 3, 5)
        result, witness = sew(left, right, ls, rs, nu=nu,
                              transition_rows=rows, transition_shift=shift)
        values = direct_sew(left, right, ls, rs, nu, rows, shift)
        assert [result.value(u) for u in range(len(values))] == values
        assert witness["enumerated_assignments"] == 0
        sewing_cases += 1
        sewing_boundary_comparisons += len(values)

    # K1(x,y1,y2), K2(y1,y2,z), K3(z,w1,w2), retaining (x,w1,w2).
    associative_cases = associative_boundary_comparisons = 0
    for trial in range(24):
        kernels = tuple(BoundaryKernel(3, random_phase(rng, 3),
                        () if trial % 3 == 0 else (Affine(rng.randrange(8), rng.randrange(2)),),
                        Fraction(rng.choice([-3, -1, 1, 5]), 4)) for _ in range(3))
        first, second, third = kernels
        nu12, nu23 = Fraction(2, 3), Fraction(-3, 5)
        first_two, _ = sew(first, second, (1, 2), (0, 1), nu=nu12)
        left_associated, _ = sew(first_two, third, (1,), (0,), nu=nu23)
        last_two, _ = sew(second, third, (2,), (0,), nu=nu23)
        right_associated, _ = sew(first, last_two, (1, 2), (0, 1), nu=nu12)
        for boundary in range(8):
            x, w = boundary & 1, boundary >> 1
            direct = nu12 * nu23 * sum(
                first.value(x | (y << 1)) * second.value(y | (z << 2))
                * third.value(z | (w << 1))
                for y in range(4) for z in range(2))
            assert left_associated.value(boundary) == right_associated.value(boundary) == direct
            associative_boundary_comparisons += 1
        associative_cases += 1

    # 80 internal and 80 retained bits: construct the entire symbolic kernel
    # without querying or enumerating a boundary table.
    paired, radicals = 32, 16
    s = b = 2 * paired + radicals
    terms = set()
    for j in range(paired):
        a, c = 2 * j, 2 * j + 1
        terms.update({(1 << a) | (1 << c),
                      (1 << a) | (1 << (s + a)),
                      (1 << c) | (1 << (s + c))})
    for j in range(2 * paired, s):
        terms.add((1 << j) | (1 << (s + j)))
    large_chart = GaussianChart(s, b, frozenset(terms), (), Fraction(1, 1 << (paired + radicals)))
    large, large_witness = normalize_kernel(large_chart)
    expected_phase = frozenset((1 << (2 * j)) | (1 << (2 * j + 1)) for j in range(paired))
    expected_support = tuple(Affine(1 << j) for j in range(2 * paired, b))
    assert large.kappa == 1 and large.phase == expected_phase and large.support == expected_support
    assert large_witness["restricted_quadratic_rank"] == 64
    assert large_witness["scalar_power"] == 48 and large_witness["enumerated_assignments"] == 0
    assert large.value(0) == 1 and large.value(3) == -1 and large.value(1 << 64) == 0

    # Canonical identity is semantic equality, including phases off the support.
    presented = BoundaryKernel(3, frozenset({1 | 4, 2, 0}),
                               (Affine(1 | 2, 1), Affine(2 | 4)), Fraction(2))
    reduced = BoundaryKernel(3, frozenset({4}),
                             (Affine(1 | 4, 1), Affine(2 | 4), Affine(2 | 4)),
                             Fraction(-2))
    assert presented != reduced and equivalent(presented, reduced)
    assert all(presented.value(u) == reduced.value(u) for u in range(8))
    zero_scalar = BoundaryKernel(3, frozenset({3}), (), Fraction(0))
    zero_support = BoundaryKernel(3, frozenset({0}), (Affine(0, 1),), Fraction(7))
    assert canonical_key(zero_scalar) == canonical_key(zero_support) == ("zero", 3)
    assert not equivalent(zero_scalar, BoundaryKernel(2, kappa=Fraction(0)))
    different = BoundaryKernel(3, frozenset(), reduced.support, Fraction(-2))
    assert not equivalent(reduced, different)
    assert any(reduced.value(u) != different.value(u) for u in range(8))

    bad = [
        lambda: normalize_kernel(GaussianChart(-1, 2)),
        lambda: normalize_kernel(GaussianChart(1, 1, frozenset({7}))),
        lambda: normalize_kernel(GaussianChart(0, 3, frozenset({7}))),
        lambda: normalize_kernel(GaussianChart(1, 0, equations=(Affine(2),))),
        lambda: normalize_kernel(GaussianChart(0, 0, kappa=0.5)),
        lambda: sew(hadamard, hadamard, (0, 0), (0, 1)),
        lambda: sew(hadamard, hadamard, (0,), (0, 1)),
        lambda: sew(hadamard, hadamard, (0, 1), (0, 1), transition_rows=(1, 1)),
        lambda: sew(hadamard, hadamard, (0,), (0,), transition_shift=2),
        lambda: hadamard.value(4),
    ]
    rejected = sum(must_reject(operation) for operation in bad)
    source = Path(__file__).with_name("controlled_gaussian_kernels.py")
    return {
        "all_checks_passed": True, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "random_complete_boundary_tables": normalizations,
        "explicit_degenerate_and_constant_cases": len(explicit),
        "boundary_value_comparisons": boundary_comparisons,
        "random_cases_with_nonzero_internal_polarization": pair_cases,
        "random_cases_with_radical_bits": radical_cases,
        "random_cases_with_internal_affine_rank": affine_rank_cases,
        "random_cases_returning_zero": zero_cases,
        "affine_transition_sewing_cases": sewing_cases,
        "sewing_boundary_value_comparisons": sewing_boundary_comparisons,
        "three_kernel_associativity_cases": associative_cases,
        "associativity_boundary_value_comparisons": associative_boundary_comparisons,
        "unnormalized_hadamards_with_explicit_half_sewing_give_identity": True,
        "invalid_inputs_rejected": rejected,
        "focused_canonical_semantic_key_groups": 3,
        "scalable_open_kernel": {
            "internal_bits": s, "boundary_bits": b, "total_bits": s + b,
            "restricted_quadratic_rank": 64, "scalar_power": 48,
            "output_scalar": str(large.kappa), "boundary_support_rank": len(large.support),
            "output_phase_terms": len(large.phase),
            "assignment_enumeration": False, "point_queries_after_construction": 3,
        },
        "scope": "Exact rational open Gaussian kernels; physical nonlinear frame certificates are external.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_checks()
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))

