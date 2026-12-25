#!/usr/bin/env python3
"""Deterministic exact checks for quadratic compatibility closure and terminals.

Usage: python controlled_constraints_checks.py --output-dir diagnostics
Complete records are written to JSON; stdout contains only a compact summary.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import random

from controlled_cubic import Affine, Chart, add, mul, substitute
from controlled_constraints import (
    QuadraticConstraintChart, compile_multipliers, constraint_summary, evaluate_constraints,
    find_rank_two_slice, linear_slice_plan, phase_value, polarization_rows, saturate,
    rank_two_failure_witness, verify_rank_two_failure_witness,
    verify_constraint_evaluation, verify_multiplier_certificate, verify_saturation,
)
from controlled_residual import build_plan, certificate_data
from controlled_residual_checks import independent_statevector, monomial_chart


def all_quadratics(n):
    monomials = [m for m in range(1 << n) if m.bit_count() <= 2]
    return [frozenset(m for i, m in enumerate(monomials) if label >> i & 1)
            for label in range(1 << len(monomials))]


def exhaustive_checks():
    count = 0
    outcomes = Counter()
    for n in range(3):
        phases = all_quadratics(n)
        for phase, q1, q2 in product(phases, repeat=3):
            chart = QuadraticConstraintChart(n, phase, (q1, q2), Fraction(1, 1 << n))
            result = evaluate_constraints(chart, max_branches=4)
            assert result.status == "exact" and result.value == chart.direct_sum()
            assert verify_constraint_evaluation(result)
            count += 1
            outcomes[result.reason] += 1
    return {"all_phase_and_two_test_systems_n_le_2": count, "terminal_reasons": dict(sorted(outcomes.items()))}


def random_checks(seed):
    rng = random.Random(seed)
    count = 0
    for _ in range(160):
        n = rng.randrange(0, 8)
        monomials = [m for m in range(1 << n) if m.bit_count() <= 2]
        phase = frozenset(m for m in monomials if rng.random() < .3)
        tests = tuple(frozenset(m for m in monomials if rng.random() < .25)
                      for _ in range(rng.randrange(0, 7)))
        chart = QuadraticConstraintChart(n, phase, tests, Fraction(rng.randrange(-3, 4), 1 << n))
        result = evaluate_constraints(chart, max_branches=64)
        dual = evaluate_constraints(chart, route="dual", max_branches=64)
        direct = chart.direct_sum()
        assert result.status == dual.status == "exact" and result.value == dual.value == direct
        assert verify_constraint_evaluation(result)
        count += 1
    # Exhaust every family of quadratic tops in a three-dimensional support.
    top_forms = [frozenset(m for j, m in enumerate((3, 5, 6)) if label >> j & 1)
                 for label in range(1, 8)]
    rank_two_families = 0
    for selector in range(1 << len(top_forms)):
        tests = tuple(q for i, q in enumerate(top_forms) if selector >> i & 1)
        chart = QuadraticConstraintChart(4, frozenset({1 | 8, 2 | 4}), tests, Fraction(1, 16))
        found = find_rank_two_slice(chart)
        assert found is not None
        assert len(found[0]) <= 2
        result = evaluate_constraints(chart, route="linear", max_branches=4)
        assert result.value == chart.direct_sum() and verify_constraint_evaluation(result)
        rank_two_families += 1
    return {"seed": seed, "random_systems_against_direct_and_dual": count,
            "exhaustive_families_in_three_dimensional_polar_support": rank_two_families}


def require_rejection(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError("an invalid certificate or input was accepted")


def boundary_examples():
    # Each restriction exposes the next affine consequence in the current span.
    chain = QuadraticConstraintChart(3, frozenset(),
        (frozenset({3}), frozenset({3, 1}), frozenset({5, 2}), frozenset({6, 4})))
    closed = evaluate_constraints(chain, max_branches=0)
    assert closed.value == 1 and closed.reason == "scalar"
    assert sum(s.kind == "affine_consequence_restriction" for s in closed.saturation.steps) == 3
    assert verify_constraint_evaluation(closed)
    # The polynomial preprocessor does not find every logical affine consequence.
    logical = QuadraticConstraintChart(3, frozenset(),
        (frozenset({3, 1}), frozenset({6, 2}), frozenset({5})))
    logical_closure = saturate(logical)
    assert logical_closure.reduced.n == 3 and len(logical_closure.reduced.constraints) == 3
    assert not any(s.kind == "affine_consequence_restriction" for s in logical_closure.steps)
    assert all(not x & 1 for x in range(8) if all(phase_value(q, x) == 0 for q in logical.constraints))
    assert logical.direct_sum() == 3
    # Even inconsistency may require the capped exact terminal.
    impossible = QuadraticConstraintChart(3, frozenset(),
        (frozenset({3, 0}), frozenset({6, 0}), frozenset({5})))
    unresolved = evaluate_constraints(impossible, max_branches=3)
    solved = evaluate_constraints(impossible, max_branches=4)
    assert unresolved.status == "unresolved" and unresolved.value is None
    assert solved.value == 0 and solved.reason == "linear_fibers"
    assert solved.gauss_calls == 0 and len(solved.branches) == 4
    assert verify_constraint_evaluation(unresolved) and verify_constraint_evaluation(solved)
    # A radical phase character outside the test-character span cancels exactly.
    cancel = QuadraticConstraintChart(3, frozenset({4}), (frozenset({3}),))
    cancelled = evaluate_constraints(cancel, max_branches=0)
    assert cancelled.value == 0 and cancelled.reason == "certified_zero"
    assert any(s.kind == "joint_radical_quotient" and not s.witness["compatible"]
               for s in cancelled.saturation.steps)
    assert verify_constraint_evaluation(cancelled)
    # An unconstrained radical bit contributes a factor of two.
    free = QuadraticConstraintChart(3, frozenset(), (frozenset({3}),))
    free_result = evaluate_constraints(free, max_branches=2)
    assert free_result.value == 6 and free_result.saturation.reduced.kappa == 2
    assert verify_constraint_evaluation(free_result)
    disjoint = QuadraticConstraintChart(4, frozenset(), (frozenset({3}), frozenset({12})), Fraction(1, 16))
    assert find_rank_two_slice(disjoint) is None  # Each rank2; their sum has rank4.
    failed_pair = rank_two_failure_witness(disjoint)
    assert failed_pair["kind"] == "pair" and failed_pair["rank"] == 4
    assert verify_rank_two_failure_witness(disjoint, failed_pair)
    rank_four_test = QuadraticConstraintChart(4, frozenset(), (frozenset({3, 12}),))
    failed_basis = rank_two_failure_witness(rank_four_test)
    assert failed_basis["kind"] == "basis" and failed_basis["rank"] == 4
    assert verify_rank_two_failure_witness(rank_four_test, failed_basis)
    assert rank_two_failure_witness(logical) is None  # Full three-dimensional top.
    assert rank_two_failure_witness(QuadraticConstraintChart(
        3, frozenset(), (frozenset({3}), frozenset({5})))) is None  # Common-line star.
    assert rank_two_failure_witness(QuadraticConstraintChart(4, frozenset(), ())) is None
    require_rejection(lambda: verify_rank_two_failure_witness(
        disjoint, {**failed_pair, "rank": 2}))
    require_rejection(lambda: verify_rank_two_failure_witness(
        disjoint, {**failed_pair, "test_combination": 0}))
    require_rejection(lambda: linear_slice_plan(disjoint, (1,)))
    require_rejection(lambda: linear_slice_plan(disjoint, (1, 1)))
    require_rejection(lambda: evaluate_constraints(QuadraticConstraintChart(1, frozenset({-1}), ())))
    # xyz with both x,y designated violates joint affinity in multiplier variables.
    bad_multiplier = Chart(3, frozenset(), ((Affine(1), Affine(2), Affine(4)),))
    require_rejection(lambda: compile_multipliers(bad_multiplier, (0, 1)))
    require_rejection(lambda: compile_multipliers(bad_multiplier, ()))
    source = Chart(4, frozenset({4 | 8}), ((Affine(8), Affine(1), Affine(2)),), Fraction(3, 7))
    compiler = compile_multipliers(source, (3,))
    assert verify_multiplier_certificate(compiler)
    assert compiler.output.kappa == Fraction(6, 7)
    assert compiler.output.direct_sum() == source.exact_sum()
    require_rejection(lambda: verify_multiplier_certificate(replace(compiler,
        output=replace(compiler.output, kappa=compiler.output.kappa / 2))))
    # A purely affine surviving test is permitted by a slice: xy|x=y equals x.
    linear_slice_plan(QuadraticConstraintChart(2, frozenset(), (frozenset({3}),)), (1 | 2,))
    return {"affine_chain": constraint_summary(closed), "logical_consequence_not_discovered": True,
            "unsatisfiable_residual_cap": constraint_summary(unresolved),
            "unsatisfiable_terminal": constraint_summary(solved),
            "radical_character_cancellation": constraint_summary(cancelled),
            "free_radical_multiplicity": constraint_summary(free_result),
            "individual_rank_two_is_insufficient": True, "invalid_inputs_or_certificates_rejected": 8,
            "rank_two_failure_witnesses": certificate_data(
                {"basis": failed_basis, "pair": failed_pair, "positive_and_negative_checks": 7}),
            "multiplier_example_certificate": compiler}


def graph_examples():
    records = []
    # The product of uv=0 indicators is exactly the independent-set count.
    for n in (3, 4, 6, 8):
        graphs = {"path": [(i, i + 1) for i in range(n - 1)],
                  "star": [(0, i) for i in range(1, n)]}
        for name, edges in graphs.items():
            tests = tuple(frozenset({(1 << i) | (1 << j)}) for i, j in edges)
            chart = QuadraticConstraintChart(n, frozenset(), tests, Fraction(1, 1 << n))
            result = evaluate_constraints(chart, max_branches=256)
            independent_sets = sum(all(not ((x >> i) & (x >> j) & 1) for i, j in edges)
                                   for x in range(1 << n))
            assert result.value == Fraction(independent_sets, 1 << n)
            assert verify_constraint_evaluation(result)
            records.append({"graph": name, "vertices": n, "edges": len(edges),
                            "independent_sets": independent_sets, **constraint_summary(result)})
    # This cyclic family has no asserted uniform small terminal parameter.
    n = 30
    cycle = QuadraticConstraintChart(n, frozenset(), tuple(
        frozenset({(1 << i) | (1 << ((i + 1) % n))}) for i in range(n)), Fraction(1, 1 << n))
    capped = evaluate_constraints(cycle, max_branches=16)
    assert capped.status == "unresolved" and not capped.branches
    assert verify_constraint_evaluation(capped)
    return {"finite_graphs": records, "large_cycle_cap": constraint_summary(capped)}


def radical_scaling_examples():
    records = []
    for blocks in (1, 4, 16, 32):
        # Base coordinates u_i,v_i,z_i, followed by multiplier coordinates a_i.
        n = 3 * blocks
        phase = frozenset([1 << (3 * i + 2) for i in range(blocks)]
                          + [(1 << (3 * i)) | (1 << (3 * (i + 1))) for i in range(blocks - 1)])
        tests = tuple(frozenset({(1 << (3 * i)) | (1 << (3 * i + 1)), 1 << (3 * i + 2)})
                      for i in range(blocks))
        chart = QuadraticConstraintChart(n, phase, tests, Fraction(1, 1 << (3 * blocks)))
        result = evaluate_constraints(chart, max_branches=1)
        expected = Fraction(1, 1 << (2 * blocks))
        assert result.value == expected and result.gauss_calls == 1
        assert result.saturation.reduced.n == 2 * blocks and not result.saturation.reduced.constraints
        assert verify_constraint_evaluation(result)
        raw_phase = add(phase, *(mul(frozenset({1 << (n + i)}), q) for i, q in enumerate(tests)))
        raw = monomial_chart(raw_phase, n + blocks, Fraction(1, 1 << (4 * blocks)))
        compiled = compile_multipliers(raw, tuple(range(n, n + blocks)))
        assert compiled.output == chart and verify_multiplier_certificate(compiled)
        slicing = build_plan(raw)
        assert len(slicing.components) == 1
        component = slicing.components[0]
        assert len(component.cover) == len(component.packing) == blocks
        if blocks <= 2:
            assert raw.exact_sum() == chart.direct_sum() == expected
        records.append({"blocks": blocks, "raw_cubic_variables": raw.n,
                        "raw_coordinate_cover_size": len(component.cover),
                        "coordinate_packing_lower_bound": len(component.packing),
                        "raw_coordinate_branches": slicing.planned_branches,
                        "comparison_scope": "Specific raw coordinate-slicing format; earlier preprocessing may also solve this family.",
                        "evaluation": constraint_summary(result)})
    return records


def rank_two_examples():
    stars, tops = [], []
    for size in (2, 8, 24):
        n = 2 * size + 2
        q = frozenset([1 | 2] + [(1 << (2 * i + 2)) | (1 << (2 * i + 3)) for i in range(size)])
        tests = tuple(frozenset({1 | (1 << (2 * i + 2)), 1 << (2 * i + 3)}) for i in range(size))
        images = [Affine((1 << n) - 1)] + [Affine(1 << i) for i in range(1, n)]
        chart = QuadraticConstraintChart(n, substitute(q, images),
            tuple(substitute(test, images) for test in tests), Fraction(1, 1 << n))
        result = evaluate_constraints(chart, max_branches=2)
        assert result.value == Fraction(1, 1 << (size + 1))
        assert result.plan.finder["kind"] == "star" and result.plan.planned_branches == 2
        assert result.saturation.reduced.n == n
        assert verify_constraint_evaluation(result)
        stars.append({"independent_tests": size, "expected": str(result.value),
                      "evaluation": constraint_summary(result)})
    for extra_pairs in (0, 8, 24):
        n = 6 + 2 * extra_pairs
        q = frozenset([1 | 8, 2 | 16, 4 | 32]
                      + [(1 << (6 + 2 * i)) | (1 << (7 + 2 * i)) for i in range(extra_pairs)])
        images = [Affine((1 << n) - 1), Affine(((1 << n) - 1) ^ 2)] + [Affine(1 << i) for i in range(2, n)]
        chart = QuadraticConstraintChart(n, substitute(q, images),
            tuple(substitute(frozenset({m}), images) for m in (3, 5, 6)), Fraction(1, 1 << n))
        result = evaluate_constraints(chart, max_branches=4)
        assert result.value == Fraction(1, 1 << (3 + extra_pairs))
        assert result.plan.finder["kind"] == "top" and result.plan.planned_branches == 4
        assert verify_constraint_evaluation(result)
        tops.append({"extra_quadratic_pairs": extra_pairs, "evaluation": constraint_summary(result)})
    return {"dense_star_families": stars, "dense_top_families": tops}


def circuit_normalization_examples():
    records = []
    for k in (1, 2, 3):
        n = 6 * k
        phase = set()
        test = {0}
        for i in range(k):
            ze, zo = 2 * i, 2 * i + 1
            we, wo, pe, po = 2 * k + ze, 2 * k + zo, 4 * k + ze, 4 * k + zo
            phase.add((1 << we) | (1 << wo))
            test.update(((1 << ze) | (1 << po), (1 << zo) | (1 << pe), (1 << pe) | (1 << po)))
        phase.update((1 << (2 * k + i)) | (1 << (4 * k + i)) for i in range(2 * k))
        chart = QuadraticConstraintChart(n, frozenset(phase), (frozenset(test),), Fraction(1, 1 << (4 * k)))
        result = evaluate_constraints(chart, max_branches=2)
        expected = Fraction((1 << k) - 1, 1 << (k + 1))
        assert result.value == expected and result.plan.route == "dual"
        assert [b.gauss.value for b in result.branches] == [1 << (4 * k), -(1 << (3 * k))]
        assert verify_constraint_evaluation(result)
        qubits = 2 * k + 1
        gates = [("H", i) for i in range(qubits)]
        for _ in range(2):
            gates += [("CCZ", 0, 2 * i + 1, 2 * i + 2) for i in range(k)]
            gates += [("H", i) for i in range(qubits)]
        direct = independent_statevector(qubits, gates, 1)
        assert direct == expected
        capped = evaluate_constraints(chart, max_branches=1)
        assert capped.status == "unresolved" and verify_constraint_evaluation(capped)
        records.append({"k": k, "circuit_qubits": qubits, "expected": str(expected),
                        "ordinary_uniform_average_prefactor": str(chart.kappa * (1 << n)),
                        "unnormalized_dual_gauss_values": [str(b.gauss.value) for b in result.branches],
                        "circuit_statevector_agrees": True, "evaluation": constraint_summary(result),
                        "cap_one_status": capped.status})
    return records


def run(output_dir: Path) -> dict:
    seed = 20261210
    boundary = boundary_examples()
    example_certificate = boundary.pop("multiplier_example_certificate")
    report = {
        "seed": seed, "exhaustive": exhaustive_checks(), "random": random_checks(seed),
        "boundaries": boundary, "graph_examples": graph_examples(),
        "joint_radical_scaling": radical_scaling_examples(),
        "rank_two_terminals": rank_two_examples(),
        "circuit_normalization_examples": circuit_normalization_examples(),
        "all_checks_passed": True,
        "source_sha256": hashlib.sha256(Path(__file__).with_name("controlled_constraints.py").read_bytes()).hexdigest(),
        "scope": "Exact quadratic closure and supplied/recognized capped terminals; not complete logical constraint propagation or universal efficient evaluation.",
    }
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "controlled_constraints_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    (output_dir / "controlled_constraints_example_certificate.json").write_text(
        json.dumps(certificate_data(example_certificate), indent=2) + "\n")
    return {"all_checks_passed": True, "exhaustive": report["exhaustive"], "random": report["random"],
            "joint_radical_block_sizes": [r["blocks"] for r in report["joint_radical_scaling"]],
            "star_test_counts": [r["independent_tests"] for r in report["rank_two_terminals"]["dense_star_families"]],
            "circuit_example_k": [r["k"] for r in report["circuit_normalization_examples"]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(run(args.output_dir), indent=2))
