#!/usr/bin/env python3
"""Exact overlap-two fusion for fixed-table cubic charts.

Imports the independent baseline controlled_cubic.py without modifying it.
Two rank-three observation row spaces meeting in dimension two can always be
replaced by one fixed g factor and a quadratic correction, with mass ratio at
most 4/5. The implementation optimizes over all eight possible merged factors.
All arithmetic and validation are exact; this is not a universal polynomial
evaluation algorithm.
"""
from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path
import random

import controlled_cubic as cc


def row_span(rows: list[int]) -> set[int]:
    """Used only for three-row observations: at most eight elements."""
    result = {0}
    for row in rows:
        result |= {x ^ row for x in tuple(result)}
    return result


def independent_basis(vectors) -> list[int]:
    basis: list[int] = []
    for v in sorted(vectors):
        if cc.gf2_rank(basis + [v]) > len(basis):
            basis.append(v)
    return basis


def factor_rows(f: cc.Factor) -> list[int]:
    return [a.mask for a in f]


def selector_in_basis(row: int, factor: cc.Factor) -> cc.Affine:
    """Return the selector row*x + offset that is one on factor's point.

    A full-rank product of three affine forms is the indicator that all three
    forms equal one. Expressing row in their linear basis determines its
    value at that unique local point.
    """
    for combination in range(8):
        candidate = 0
        point_value = 0
        for j in range(3):
            if (combination >> j) & 1:
                candidate ^= factor[j].mask
                point_value ^= factor[j].const ^ 1
        if candidate == row:
            return cc.Affine(row, point_value ^ 1)
    raise ValueError("requested row is not in the factor row space")


def encode_factor(factor: cc.Factor) -> list[list[int]]:
    return [[a.mask, a.const] for a in factor]


def decode_factor(data: list[list[int]]) -> cc.Factor:
    return tuple(cc.Affine(mask, const) for mask, const in data)


def transform_pair(chart: cc.Chart, first: int, second: int,
                   optimize: bool = True) -> tuple[cc.Chart, dict]:
    """Apply the certified merge to one pair; record a reversible witness.

    optimize=False uses the constructive rank-at-most-two correction.
    optimize=True tries the eight complete possibilities for the merged
    factor and chooses the smallest resulting mass. This cannot be worse.
    """
    chart.validate()
    if not chart.kappa:
        raise ValueError("a zero chart needs no overlap transformation")
    if not 0 <= first < second < len(chart.factors):
        raise ValueError("indices must satisfy 0 <= first < second < factor count")
    left, right = chart.factors[first], chart.factors[second]
    if cc.gf2_rank(factor_rows(left)) != 3 or cc.gf2_rank(factor_rows(right)) != 3:
        raise ValueError("both selected observations must have rank three")
    left_span, right_span = row_span(factor_rows(left)), row_span(factor_rows(right))
    common = left_span & right_span
    common_basis = independent_basis(common)
    if len(common_basis) != 2:
        raise ValueError("the selected row-space intersection must have dimension two")
    a, b = common_basis
    c = min(left_span - common)
    d = min(right_span - common)
    assert cc.gf2_rank([a, b, c, d]) == 4

    A, B, C = (selector_in_basis(row, left) for row in (a, b, c))
    A1, B1, D = (selector_in_basis(row, right) for row in (a, b, d))
    normalized_left = (A, B, C)
    normalized_right = (A1, B1, D)
    assert cc.factor_poly(normalized_left) == cc.factor_poly(left)
    assert cc.factor_poly(normalized_right) == cc.factor_poly(right)
    canonical = (A, B, cc.Affine(c ^ d, C.const ^ D.const))
    old_phase = cc.add(cc.factor_poly(left), cc.factor_poly(right))
    canonical_correction = cc.add(old_phase, cc.factor_poly(canonical))
    affine_difference = cc.add(cc.mul(A.polynomial(), B.polynomial()),
                               cc.mul(A1.polynomial(), B1.polynomial()))
    assert all(m.bit_count() <= 1 for m in affine_difference)
    assert canonical_correction == cc.mul(affine_difference, D.polynomial())
    canonical_rank = cc.quadratic_rank(canonical_correction, chart.n)
    assert canonical_rank in (0, 2)

    candidates = [canonical]
    if optimize:
        candidates = [tuple(cc.Affine(row, (offset >> j) & 1)
                            for j, row in enumerate((a, b, c ^ d)))
                      for offset in range(8)]
    scored = []
    for merged in candidates:
        correction = cc.add(old_phase, cc.factor_poly(merged))
        rho = cc.quadratic_rank(correction, chart.n)
        q_new = cc.add(chart.q, correction)
        new_rank = cc.quadratic_rank(q_new, chart.n)
        # Maximize the new scaffold rank; prefer the smaller correction rank.
        key = (-new_rank, rho, tuple(x.const for x in merged))
        scored.append((key, merged, correction, q_new, rho, new_rank))
    _, merged, correction, q_new, rho, new_rank = min(scored)
    remaining = tuple(f for i, f in enumerate(chart.factors)
                      if i not in (first, second))
    out = replace(chart, q=q_new, factors=remaining + (merged,))
    out.validate()
    ratio = out.mass() / chart.mass()
    assert ratio <= Fraction(4, 5)
    info = {
        "move": "overlap_two_fusion",
        "first": first,
        "second": second,
        "old_factor_count": len(chart.factors),
        "old_factors": [encode_factor(left), encode_factor(right)],
        "merged_factor": encode_factor(merged),
        "correction": sorted(correction),
        "common_basis": common_basis,
        "complements": [c, d],
        "canonical_correction_rank": canonical_rank,
        "correction_rank": rho,
        "old_quadratic_rank": cc.quadratic_rank(chart.q, chart.n),
        "new_quadratic_rank": new_rank,
        "mass_ratio": str(ratio),
        "optimized_over_eight": optimize,
    }
    return out, info


def inverse_transform(out: cc.Chart, witness: dict) -> cc.Chart:
    """Undo exactly this merge before subsequent changes to its output.

    This is an algebraic inverse, not a mass-monotone preprocessing move.
    """
    if witness["move"] != "overlap_two_fusion":
        raise ValueError("wrong witness type")
    first, second = witness["first"], witness["second"]
    count = witness["old_factor_count"]
    merged = decode_factor(witness["merged_factor"])
    if len(out.factors) != count - 1 or out.factors[-1] != merged:
        raise ValueError("the supplied chart is not the witnessed merge output")
    left, right = (decode_factor(data) for data in witness["old_factors"])
    retained = iter(out.factors[:-1])
    factors = tuple(left if j == first else right if j == second else next(retained)
                    for j in range(count))
    result = replace(out, q=cc.add(out.q, frozenset(witness["correction"])),
                     factors=factors)
    result.validate()
    return result


def find_move(chart: cc.Chart, optimize: bool = True) -> tuple[cc.Chart, dict] | None:
    """Find an overlap-two pair in polynomial work, or return None."""
    if not chart.kappa:
        return None
    spans = [row_span(factor_rows(f)) if cc.gf2_rank(factor_rows(f)) == 3 else None
             for f in chart.factors]
    for i, span in enumerate(spans):
        if span is None:
            continue
        for j in range(i + 1, len(spans)):
            if spans[j] is not None and len(span & spans[j]) == 4:
                return transform_pair(chart, i, j, optimize=optimize)
    return None


def simplify_with_overlap(chart: cc.Chart, verify_small: bool = False
                          ) -> tuple[cc.Chart, list[dict]]:
    """Baseline preprocessing plus the new merge; no baseline file is edited."""
    chart.validate()
    moves = []
    initial_potential = chart.n + len(chart.factors)
    while chart.kappa:
        found = cc.eliminate_hidden_bit(chart)
        if found is None:
            found = cc.fuse_dependency(chart)
        if found is None:
            found = find_move(chart)
        if found is None:
            found = cc.fuse_shared_pair(chart)
        if found is None:
            break
        out, info = found
        out.validate()
        assert out.mass() <= chart.mass()
        assert out.n + len(out.factors) < chart.n + len(chart.factors)
        if verify_small and chart.n <= 12:
            assert out.exact_sum() == chart.exact_sum()
        info.update(n_before=chart.n, n_after=out.n,
                    s_before=len(chart.factors), s_after=len(out.factors),
                    mass_before=str(chart.mass()), mass_after=str(out.mass()))
        moves.append(info)
        chart = out
    assert len(moves) <= initial_potential
    if chart.kappa:
        assert chart.n <= 3 * len(chart.factors)
        assert cc.eliminate_hidden_bit(chart) is None
        assert cc.fuse_dependency(chart) is None
        assert find_move(chart) is None
        for i, f in enumerate(chart.factors):
            assert cc.gf2_rank(factor_rows(f)) == 3
            for g in chart.factors[i + 1:]:
                assert len(row_span(factor_rows(f)) & row_span(factor_rows(g))) <= 2
    return chart, moves


def phase(chart: cc.Chart) -> cc.Poly:
    return cc.add(chart.q, *(cc.factor_poly(f) for f in chart.factors))


def random_basis(rng: random.Random, n: int, count: int) -> list[int]:
    result = []
    while len(result) < count:
        v = rng.randrange(1, 1 << n)
        if cc.gf2_rank(result + [v]) > len(result):
            result.append(v)
    return result


def mix_factor(rng: random.Random, rows: list[int]) -> cc.Factor:
    matrix = random_basis(rng, 3, 3)
    result = []
    for local_row in matrix:
        ambient = 0
        for j in range(3):
            if (local_row >> j) & 1:
                ambient ^= rows[j]
        result.append(cc.Affine(ambient, rng.randrange(2)))
    return tuple(result)


def run_checks() -> dict:
    A = cc.Affine
    left = (A(1), A(2), A(4))
    right = (A(1, 1), A(2), A(8))
    # Sharp even after optimizing over all eight merged affine points.
    sharp = cc.Chart(4, frozenset({5, 6, 9}), (left, right))
    reduced, witness = transform_pair(sharp, 0, 1)
    assert reduced.mass() / sharp.mass() == Fraction(4, 5)
    assert witness["old_quadratic_rank"] == 4
    assert witness["new_quadratic_rank"] == 2
    assert phase(sharp) == phase(reduced)
    assert inverse_transform(reduced, witness) == sharp

    # A careless choice of merged offsets can lose four units of rank.
    bad_factor = (A(1), A(2, 1), A(12))
    bad_correction = cc.add(cc.factor_poly(left), cc.factor_poly(right),
                            cc.factor_poly(bad_factor))
    assert cc.quadratic_rank(bad_correction, 4) == 4
    bad_input = cc.Chart(4, bad_correction, (left, right))
    bad_output = cc.Chart(4, frozenset(), (bad_factor,))
    assert phase(bad_input) == phase(bad_output)
    assert bad_output.mass() / bad_input.mass() == Fraction(8, 5)
    safe_output, _ = transform_pair(bad_input, 0, 1)
    assert safe_output.mass() / bad_input.mass() <= Fraction(4, 5)

    # A rank-four correction can be beneficial when it raises scaffold rank.
    zero_scaffold = cc.Chart(4, frozenset(), (left, right))
    optimized_zero, zero_info = transform_pair(zero_scaffold, 0, 1)
    assert zero_info["correction_rank"] == 4
    assert optimized_zero.mass() / zero_scaffold.mass() == Fraction(1, 10)

    # Exhaust all 8 x 8 original affine offsets on the canonical row spaces.
    offset_checks = 0
    for a in range(8):
        for b in range(8):
            f = tuple(A(row, a >> j & 1) for j, row in enumerate((1, 2, 4)))
            g = tuple(A(row, b >> j & 1) for j, row in enumerate((1, 2, 8)))
            chart = cc.Chart(4, frozenset({3, 9}), (f, g), Fraction(3, 7))
            out, info = transform_pair(chart, 0, 1)
            assert phase(chart) == phase(out)
            assert chart.exact_sum() == out.exact_sum()
            assert inverse_transform(out, info) == chart
            offset_checks += 1

    # Arbitrary ambient embeddings, GL(3,2) bases, offsets, and scaffold phases.
    rng = random.Random(264278)
    ratios: dict[str, int] = {}
    randomized_checks = 256
    for _ in range(randomized_checks):
        n = rng.randrange(4, 9)
        a, b, c, d = random_basis(rng, n, 4)
        left = mix_factor(rng, [a, b, c])
        right = mix_factor(rng, [a, b, d])
        quadratic_monomials = [0] + [1 << i for i in range(n)]
        quadratic_monomials += [(1 << i) | (1 << j)
                                for i in range(n) for j in range(i + 1, n)]
        q = frozenset(m for m in quadratic_monomials if rng.randrange(2))
        chart = cc.Chart(n, q, (left, right), Fraction(rng.randrange(1, 8), 16))
        out, info = transform_pair(chart, 0, 1)
        canonical, canonical_info = transform_pair(chart, 0, 1, optimize=False)
        assert phase(chart) == phase(out) == phase(canonical)
        assert chart.exact_sum() == out.exact_sum()
        assert inverse_transform(out, info) == chart
        assert canonical_info["correction_rank"] in (0, 2)
        assert out.mass() <= canonical.mass()
        ratios[info["mass_ratio"]] = ratios.get(info["mass_ratio"], 0) + 1

    # The two low-overlap cases have no admissible pair merge.
    no_merge = [
        cc.Chart(5, frozenset(), ((A(1), A(2), A(4)),
                                (A(1), A(8), A(16)))),
        cc.Chart(6, frozenset(), ((A(1), A(2), A(4)),
                                (A(8), A(16), A(32)))),
    ]
    for chart in no_merge:
        assert find_move(chart) is None
        final, moves = simplify_with_overlap(chart, verify_small=True)
        assert not moves and final == chart
    final, moves = simplify_with_overlap(sharp, verify_small=True)
    assert final.exact_sum() == sharp.exact_sum()
    return {
        "sharp_optimized_ratio": "4/5",
        "unsafe_offset_ratio": "8/5",
        "beneficial_rank_four_correction_ratio": "1/10",
        "exhaustive_offset_checks": offset_checks,
        "randomized_embedding_basis_offset_phase_checks": randomized_checks,
        "randomized_mass_ratios": dict(sorted(ratios.items())),
        "low_overlap_obstruction_examples": 2,
        "inverse_witness_checks": 1 + offset_checks + randomized_checks,
        "integrated_preprocessor_sharp_example": {
            "moves": len(moves), "terminal_n": final.n,
            "terminal_factors": len(final.factors), "value": str(final.exact_sum())
        },
        "scope": "Exact finite diagnostics; no claim of universal efficient evaluation."
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not args.check:
        parser.error("use --check for exact finite diagnostics")
    result = run_checks()
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
