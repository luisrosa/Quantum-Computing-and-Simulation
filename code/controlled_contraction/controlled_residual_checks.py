#!/usr/bin/env python3
"""Bounded exact diagnostics and reproducible residual-family comparison."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import random

from controlled_cubic import Affine, Chart, compile_circuit, simplify
from controlled_residual import (
    build_common_line_plan, build_linear_slice_plan, build_plan, certificate_data,
    evaluate_residual, evaluation_summary, expanded_phase, quadratic_gauss,
    verify_evaluation, verify_plan,
)


def direct_phase_sum(p, n):
    return sum(1 - 2 * (sum((x & m) == m for m in p) & 1) for x in range(1 << n))


def independent_statevector(n, gates, parity, input_bits=0):
    """Path updates on integer amplitudes, independent of all chart algorithms."""
    state = [0] * (1 << n)
    state[input_bits] = 1
    hadamards = 0
    for kind, *wires in gates:
        if kind == "H":
            bit = 1 << wires[0]
            new = [0] * len(state)
            for x, amplitude in enumerate(state):
                new[x & ~bit] += amplitude
                new[x | bit] += (-amplitude if x & bit else amplitude)
            state = new
            hadamards += 1
        else:
            mask = sum(1 << wire for wire in wires)
            state = [(-a if x & mask == mask else a) for x, a in enumerate(state)]
    if sum(a * a for a in state) != 1 << hadamards:
        raise AssertionError("statevector norm changed")
    numerator = sum((-1 if (x & parity).bit_count() & 1 else 1) * a * a
                    for x, a in enumerate(state))
    return Fraction(numerator, 1 << hadamards)


def monomial_chart(p, n, kappa=Fraction(1)):
    q = frozenset(m for m in p if m.bit_count() < 3)
    factors = tuple(tuple(Affine(1 << i) for i in range(n) if (m >> i) & 1)
                    for m in sorted(p) if m.bit_count() == 3)
    return Chart(n, q, factors, kappa)


def require_rejection(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("invalid certificate was accepted")


def random_checks(rng):
    count = {"quadratic_gauss": 0, "cubic_phase": 0, "affine_basis": 0,
             "random_affine_factors": 0, "small_circuits": 0}
    for _ in range(180):
        n = rng.randrange(0, 10)
        p = frozenset(m for m in range(1 << n) if m.bit_count() <= 2 and rng.random() < .3)
        g = quadratic_gauss(p, n)
        assert g.value == direct_phase_sum(p, n)
        assert g.rank % 2 == 0 and g.radical_dimension == n - g.rank
        count["quadratic_gauss"] += 1
    for _ in range(140):
        n = rng.randrange(0, 10)
        p = frozenset(m for m in range(1 << n) if m.bit_count() <= 3 and rng.random() < .15)
        chart = monomial_chart(p, n, Fraction(rng.randrange(-3, 4), 1 << n))
        result = evaluate_residual(chart, max_branches=1024)
        assert result.status == "exact" and result.value == chart.kappa * direct_phase_sum(p, n)
        assert verify_evaluation(chart, result)
        assert all(len(c.packing) <= len(c.cover) <= 3 * len(c.packing) for c in result.plan.components)
        count["cubic_phase"] += 1
        # Compose elementary invertible row operations, then add a translation.
        rows = [1 << i for i in range(n)]
        for _ in range(3 * n):
            if n > 1:
                i, j = rng.sample(range(n), 2)
                rows[i] ^= rows[j]
        images = tuple(Affine(r, rng.randrange(2)) for r in rows)
        moved = evaluate_residual(chart, plan=build_plan(chart, basis_images=images), max_branches=1024)
        assert moved.value == result.value and verify_evaluation(chart, moved)
        count["affine_basis"] += 1
    for _ in range(80):
        n = rng.randrange(1, 9)
        q = frozenset(m for m in range(1 << n) if m.bit_count() <= 2 and rng.random() < .2)
        factors = tuple(tuple(Affine(rng.randrange(1 << n), rng.randrange(2)) for _ in range(3))
                        for _ in range(rng.randrange(0, 7)))
        chart = Chart(n, q, factors, Fraction(1, 1 << n))
        result = evaluate_residual(chart, max_branches=1024)
        assert result.value == chart.exact_sum() and verify_evaluation(chart, result)
        count["random_affine_factors"] += 1
    for _ in range(100):
        n = rng.randrange(1, 5)
        gates = []
        for _ in range(rng.randrange(0, 15)):
            kind = rng.choice(["H", "Z"] + (["CZ"] if n >= 2 else []) + (["CCZ"] if n >= 3 else []))
            arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}[kind]
            gates.append((kind, *rng.sample(range(n), arity)))
        parity, initial = rng.randrange(1 << n), rng.randrange(1 << n)
        chart, _ = compile_circuit(n, gates, parity, initial)
        result = evaluate_residual(chart, max_branches=4096)
        assert result.status == "exact"
        assert result.value == independent_statevector(n, gates, parity, initial)
        assert verify_evaluation(chart, result)
        count["small_circuits"] += 1
    return count


def matched_family():
    records = []
    triples = tuple(itertools.combinations(range(4), 3))
    for sequence in itertools.product(triples, repeat=3):
        gates = [("H", i) for i in range(4)]
        for triple in sequence:
            gates += [("CCZ", *triple)] + [("H", i) for i in range(4)]
        chart, _ = compile_circuit(4, gates, 1)
        reduced, ledger = simplify(chart)
        direct = independent_statevector(4, gates, 1)
        raw = evaluate_residual(chart, max_branches=4096)
        result = evaluate_residual(reduced, max_branches=4096)
        assert raw.status == result.status == "exact"
        assert raw.value == result.value == direct
        assert verify_evaluation(chart, raw) and verify_evaluation(reduced, result)
        capped = evaluate_residual(reduced, max_branches=1)
        assert verify_evaluation(reduced, capped)
        records.append({
            "triples": ["".join(map(str, t)) for t in sequence],
            "expectation": str(direct), "preprocessor_moves": len(ledger),
            "preprocessor_terminal": reduced.n == 0 or reduced.kappa == 0,
            "preprocessor_residual_n": reduced.n,
            "preprocessor_residual_factors": len(reduced.factors),
            "raw_evaluation": evaluation_summary(raw),
            "residual_evaluation": evaluation_summary(result),
            "cap_one_status": capped.status,
        })
    residual = [r for r in records if not r["preprocessor_terminal"]]
    return {
        "instances": len(records), "preprocessor_terminals": len(records) - len(residual),
        "preprocessor_residuals": len(residual), "exact_residual_backend_results": len(records),
        "raw_branch_histogram": dict(sorted(Counter(r["raw_evaluation"]["used_branches"] for r in records).items())),
        "residual_branch_histogram": dict(sorted(Counter(r["residual_evaluation"]["used_branches"] for r in records).items())),
        "nonterminal_residual_branch_histogram": dict(sorted(Counter(r["residual_evaluation"]["used_branches"] for r in residual).items())),
        "cap_one_unresolved": sum(r["cap_one_status"] == "unresolved" for r in records),
        "records": records,
    }


def scalable_examples():
    disjoint, common = [], []
    for blocks in (1, 4, 16, 64):
        n = 3 * blocks
        factors = tuple(tuple(Affine(1 << (3 * j + k)) for k in range(3)) for j in range(blocks))
        chart = Chart(n, frozenset(), factors, Fraction(1, 1 << n))
        result = evaluate_residual(chart, max_branches=2 * blocks)
        assert result.value == Fraction(3, 4) ** blocks and verify_evaluation(chart, result)
        assert result.used_branches == 2 * blocks
        capped = evaluate_residual(chart, max_branches=2 * blocks - 1)
        assert capped.status == "unresolved" and verify_evaluation(chart, capped)
        disjoint.append({"blocks": blocks, "envelope": str(chart.mass()),
                         "expected": str(Fraction(3, 4) ** blocks),
                         "evaluation": evaluation_summary(result),
                         "one_fewer_call_status": capped.status})
    for blocks in (1, 4, 12, 32):
        n = 2 * blocks + 1
        line = (1 << n) - 1  # An invertible scrambling hides the common coordinate.
        factors = tuple((Affine(line), Affine(1 << (2 * j + 1)), Affine(1 << (2 * j + 2)))
                        for j in range(blocks))
        chart = Chart(n, frozenset(), factors, Fraction(1, 1 << n))
        plan = build_common_line_plan(chart)
        assert plan is not None
        result = evaluate_residual(chart, plan=plan, max_branches=2)
        expected = (1 + Fraction(1, 1 << blocks)) / 2
        assert result.value == expected and verify_evaluation(chart, result)
        ordinary = evaluate_residual(chart, max_branches=16)
        common.append({"blocks": blocks, "common_line": line, "envelope": str(chart.mass()),
                       "expected": str(expected), "linear_slice_evaluation": evaluation_summary(result),
                       "coordinate_only_cap_16": evaluation_summary(ordinary)})
    return {"disjoint_cubic_blocks": disjoint, "scrambled_common_line": common}


def boundary_checks():
    x, y, z = Affine(1), Affine(2), Affine(4)
    chart = Chart(3, frozenset(), ((x, y, z),), Fraction(1, 8))
    plan = build_plan(chart)
    require_rejection(lambda: verify_plan(chart, replace(plan, components=(replace(plan.components[0], cover=()),))))
    require_rejection(lambda: build_plan(chart, basis_images=(x, x, z)))
    result = evaluate_residual(chart, max_branches=2)
    first = result.evaluated[0]
    wrong_branch = replace(first.branches[0], gauss=replace(first.branches[0].gauss, value=99))
    wrong_first = replace(first, branches=(wrong_branch,) + first.branches[1:])
    require_rejection(lambda: verify_evaluation(chart, replace(result, evaluated=(wrong_first,))))
    require_rejection(lambda: evaluate_residual(Chart(1, frozenset({-1}), ())))
    disjoint = Chart(6, frozenset(), ((x, y, z), (Affine(8), Affine(16), Affine(32))), Fraction(1, 64))
    require_rejection(lambda: build_linear_slice_plan(disjoint, (1,)))
    require_rejection(lambda: build_linear_slice_plan(disjoint, (1, 1)))
    # A vanishing cubic top does not mean the restricted polynomial is zero:
    # xyz on the fiber x=y is xz, while the other fiber is identically zero.
    nonzero_quadratic_slice = build_linear_slice_plan(chart, (1 | 2,))
    slice_result = evaluate_residual(chart, plan=nonzero_quadratic_slice, max_branches=2)
    assert slice_result.value == Fraction(3, 4) and verify_evaluation(chart, slice_result)
    # An isolated linear phase sums to zero and certifies a large unevaluated product.
    zero_chart = Chart(7, frozenset({64}), disjoint.factors, Fraction(1, 128))
    zero = evaluate_residual(zero_chart, max_branches=1)
    assert zero.status == "exact" and zero.value == 0 and zero.used_branches == 1
    assert len(zero.unresolved_components) == 2 and verify_evaluation(zero_chart, zero)
    scalar_zero = replace(disjoint, kappa=Fraction(0))
    assert verify_evaluation(scalar_zero, evaluate_residual(scalar_zero, max_branches=0))
    scalar = Chart(0, frozenset({0}), (), Fraction(7, 9))
    scalar_result = evaluate_residual(scalar, max_branches=0)
    assert scalar_result.value == Fraction(-7, 9) and verify_evaluation(scalar, scalar_result)
    # Quadratic cross-terms must join cubic blocks in the component graph.
    factors = disjoint.factors + ((Affine(64), Affine(128), Affine(256)),)
    connected = Chart(9, frozenset({1 | 8, 8 | 64}), factors, Fraction(1, 512))
    connected_plan = build_plan(connected)
    assert len(connected_plan.components) == 1
    joined = evaluate_residual(connected, max_branches=16)
    assert joined.value == connected.exact_sum() and verify_evaluation(connected, joined)
    return {"invalid_certificate_rejections": 6, "zero_short_circuit": evaluation_summary(zero),
            "scalar_boundary_cases": 2, "quadratic_coupling_component_check": True,
            "nonzero_quadratic_linear_slice": True}


def run(directory):
    seed = 20261209
    report = {
        "seed": seed,
        "core_sha256": hashlib.sha256(Path(__file__).with_name("controlled_cubic.py").read_bytes()).hexdigest(),
        "residual_sha256": hashlib.sha256(Path(__file__).with_name("controlled_residual.py").read_bytes()).hexdigest(),
        "random_checks": random_checks(random.Random(seed)),
        "boundary_checks": boundary_checks(),
        "matched_family": matched_family(),
        "scalable_examples": scalable_examples(),
        "interpretation": "Exact finite implementation checks and proved parameterized families; no asymptotic hardness inference.",
    }
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "controlled_residual_results.json").write_text(json.dumps(report, indent=2) + "\n")
    example = Chart(3, frozenset(), ((Affine(1), Affine(2), Affine(4)),), Fraction(1, 8))
    certificate = evaluate_residual(example, max_branches=2)
    (directory / "controlled_residual_example_certificate.json").write_text(
        json.dumps(certificate_data(certificate), indent=2) + "\n")
    return {
        "seed": seed, "random_checks": report["random_checks"],
        "matched_family": {k: v for k, v in report["matched_family"].items() if k != "records"},
        "scalable_examples": {
            "disjoint_block_sizes": [r["blocks"] for r in report["scalable_examples"]["disjoint_cubic_blocks"]],
            "scrambled_common_line_sizes": [r["blocks"] for r in report["scalable_examples"]["scrambled_common_line"]],
        },
        "all_checks_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(run(args.output_dir), indent=2))
