#!/usr/bin/env python3
"""Exact finite and scalable diagnostics of the Gaussian character trellis."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import random

from controlled_cubic import Affine, circuit_expectation_direct
from controlled_trellis import (
    WeightedGaussianChart, compile_literal, cut_profile, evaluate_chart,
    evaluate_circuit, fixed_g_table, reorder_blocks,
)


def term_value(chart, assignment):
    if any(q.value(assignment) for q in chart.constraints):
        return Fraction(0)
    sign = (-1) ** (sum((assignment & m) == m for m in chart.phase) & 1)
    value = chart.kappa * sign
    offset = 0
    for size, table in zip(chart.block_sizes, chart.tables):
        value *= table[(assignment >> offset) & ((1 << size) - 1)]
        offset += size
    return value


def direct_sum(chart):
    if chart.n > 10:
        raise ValueError("diagnostic full-assignment enumeration is capped")
    return sum((term_value(chart, x) for x in range(1 << chart.n)), Fraction(0))


def rational_rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for column in range(len(rows[0]) if rows else 0):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        divisor = rows[rank][column]
        rows[rank] = [value / divisor for value in rows[rank]]
        for j in range(len(rows)):
            if j != rank and rows[j][column]:
                multiple = rows[j][column]
                rows[j] = [a - multiple * b for a, b in zip(rows[j], rows[rank])]
        rank += 1
    return rank


def direct_cut_rank(chart, cut):
    if chart.n > 7:
        raise ValueError("diagnostic unfolding matrices are capped")
    matrix = [[term_value(chart, p | (f << cut)) for f in range(1 << (chart.n - cut))]
              for p in range(1 << cut)]
    return rational_rank(matrix)


def quotient_separation(m):
    # Active variables p_0,...,p_(m-1), f_0,...,f_m occupy the first bit of
    # each three-bit fixed-g table.  All remaining table bits are constrained 0.
    blocks = 2 * m + 1
    constraints = [Affine(1 << (3 * j + offset))
                   for j in range(blocks) for offset in (1, 2)]
    phase = set()
    for j in range(m):
        p, f, following = 3 * j, 3 * (m + j), 3 * (m + j + 1)
        constraints.append(Affine((1 << f) | (1 << following)))
        phase.update({(1 << p) | (1 << f), (1 << p) | (1 << following)})
    return WeightedGaussianChart((3,) * blocks, frozenset(phase), tuple(constraints),
                                 (fixed_g_table(),) * blocks)


def identity_layers(m):
    n = 3 * m
    layer = [("CCZ", 3 * j, 3 * j + 1, 3 * j + 2) for j in range(m)]
    return n, [("H", i) for i in range(n)] + layer + layer + [("H", i) for i in range(n)]


def must_reject(operation):
    try:
        operation()
    except (TypeError, ValueError):
        return True
    raise AssertionError("invalid input was accepted")


def run_checks():
    rng = random.Random(20261213)
    # All 128 quadratic ANFs on three bits, crossed with every one-equation
    # affine system (and the absent system), with signed nonzero local tables.
    monomials = [0, 1, 2, 4, 3, 5, 6]
    systems = [()] + [(Affine(mask, const),) for mask in range(8) for const in range(2)]
    tables = ((Fraction(2, 3), Fraction(-1, 5)),
              (Fraction(1, 2), Fraction(3, 7)),
              (Fraction(-2), Fraction(1, 3)))
    exhaustive_sums = exhaustive_cut_ranks = 0
    for coefficients in range(1 << len(monomials)):
        phase = frozenset(monomials[i] for i in range(len(monomials)) if coefficients >> i & 1)
        for equations in systems:
            chart = WeightedGaussianChart((1, 1, 1), phase, equations, tables, Fraction(-3, 5))
            result = evaluate_chart(chart)
            assert result["status"] == "exact" and result["value"] == direct_sum(chart)
            for profile in result["profiles"]:
                rank = direct_cut_rank(chart, profile["prefix_bits"])
                assert rank == profile["gaussian_cut_matrix_rank"]
                assert profile["weighted_cut_rank_exact"]
                exhaustive_cut_ranks += 1
            exhaustive_sums += 1

    random_sums = random_rank_bounds = permutation_checks = 0
    for trial in range(120):
        n = trial % 9
        sizes, remaining = [], n
        while remaining:
            size = rng.randrange(1, min(3, remaining) + 1)
            sizes.append(size)
            remaining -= size
        if not sizes and trial % 2:
            sizes = [0]
        terms = [0] + [1 << i for i in range(n)]
        terms += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        phase = frozenset(m for m in terms if not rng.randrange(2))
        equations = tuple(Affine(rng.randrange(1 << n), rng.randrange(2))
                          for _ in range(trial % 4))
        local = tuple(tuple(Fraction(rng.choice([-3, -1, 0, 1, 2]), rng.choice([1, 2, 3, 5]))
                            for _ in range(1 << size)) for size in sizes)
        chart = WeightedGaussianChart(tuple(sizes), phase, equations, local,
                                      Fraction(rng.choice([-2, -1, 1, 3]), 7))
        result = evaluate_chart(chart)
        assert result["status"] == "exact" and result["value"] == direct_sum(chart)
        random_sums += 1
        if n <= 5:
            for profile in result["profiles"]:
                rank = direct_cut_rank(chart, profile["prefix_bits"])
                if profile["weighted_cut_rank_exact"]:
                    assert rank == profile["gaussian_cut_matrix_rank"]
                else:
                    assert rank <= profile["gaussian_cut_matrix_rank"]
                random_rank_bounds += 1
        order = list(range(len(sizes)))
        rng.shuffle(order)
        permuted = reorder_blocks(chart, tuple(order))
        assert evaluate_chart(permuted)["value"] == result["value"]
        permutation_checks += 1

    # Every two-gate word over the ten literal three-wire gates, with all eight
    # output parity masks; the H layers make diagonal gates nontrivial.
    alphabet = ([("H", i) for i in range(3)] + [("Z", i) for i in range(3)]
                + [("CZ", *pair) for pair in combinations(range(3), 2)] + [("CCZ", 0, 1, 2)])
    literal_comparisons = 0
    for word in product(alphabet, repeat=2):
        gates = [("H", i) for i in range(3)] + list(word) + [("H", i) for i in range(3)]
        for parity in range(8):
            result = evaluate_circuit(3, gates, parity)
            assert result["status"] == "exact"
            assert result["value"] == circuit_expectation_direct(3, gates, parity)
            assert result["circuit_compiler"]["outer_scalar_before_phase_constant"] == "1"
            literal_comparisons += 1
    random_circuits = 0
    triples = list(combinations(range(4), 3))
    for trial in range(40):
        gates = [("H", i) for i in range(4)]
        for _ in range(2):
            gates.append(("CCZ", *rng.choice(triples)))
            gates.extend([("H", rng.randrange(4)), ("Z", rng.randrange(4)),
                          ("CZ", *rng.choice(list(combinations(range(4), 2))))])
        gates.extend(("H", i) for i in range(4))
        parity, input_bits = rng.randrange(16), rng.randrange(16)
        result = evaluate_circuit(4, gates, parity, input_bits=input_bits)
        assert result["value"] == circuit_expectation_direct(4, gates, parity, input_bits)
        random_circuits += 1

    # Connected fixed-g chart: phase lies in the affine constraint ideal.
    # The quotient frontier is <=1; the unquotiented frontier peaks at m+1.
    m = 10
    separated = evaluate_chart(quotient_separation(m), max_frontier_states=2, max_transitions=1000)
    expected = Fraction(3, 4) ** (m + 1) + Fraction(1, 4) ** (m + 1)
    assert separated["status"] == "exact" and separated["value"] == expected
    assert separated["work"]["max_width"] == 1
    assert separated["work"]["max_unquotiented_width"] == m + 1

    # A connected sliding-window CCZ family, derived directly from literal gates.
    # Delta_(e0) f=x1*x2, so the selected expectation is 1/2 for every n>=3.
    n = 48
    chain = ([("H", i) for i in range(n)]
             + [("CCZ", i, i + 1, i + 2) for i in range(n - 2)]
             + [("H", i) for i in range(n)])
    scalable = evaluate_circuit(n, chain, 1, max_frontier_states=8, max_transitions=5000)
    assert scalable["status"] == "exact" and scalable["value"] == Fraction(1, 2)
    assert scalable["work"]["max_width"] == 3
    assert scalable["work"]["max_frontier_states_actual"] <= 8
    assert scalable["circuit_compiler"]["frequency_bits"] == 276

    # Raw width is not intrinsic difficulty: H D D H = I.  The selected
    # chronological block order has width 3m, but identity simplification is free.
    n_identity, identity = identity_layers(3)
    limited = evaluate_circuit(n_identity, identity, 1,
                              max_frontier_states=8, max_transitions=100000)
    assert circuit_expectation_direct(n_identity, identity, 1) == 1
    assert limited["status"] == "unresolved" and limited["value"] is None
    assert limited["work"]["max_width"] == 9
    assert limited["work"]["candidate_transitions_inspected"] == 0
    # Reordering summation blocks groups the already compiled independent pieces.
    chart, _ = compile_literal(n_identity, identity, 1)
    # Each doubled physical gate is two consecutive blocks.  Group its two
    # occurrences, without changing any physical gate in the circuit.
    order = tuple(block for component in range(3)
                  for gate_index in (component, component + 3)
                  for block in (2 * gate_index, 2 * gate_index + 1))
    regrouped = evaluate_chart(reorder_blocks(chart, order), max_frontier_states=8)
    assert regrouped["status"] == "exact" and regrouped["value"] == 1
    assert regrouped["work"]["max_width"] == 3

    transition_capped = evaluate_chart(quotient_separation(3),
                                      max_frontier_states=2, max_transitions=0)
    assert transition_capped["status"] == "unresolved" and transition_capped["value"] is None
    assert transition_capped["work"]["candidate_transitions_inspected"] == 0

    zero = WeightedGaussianChart((), frozenset({0}), (), (), Fraction(0))
    assert evaluate_chart(zero, max_frontier_states=0, max_transitions=0)["value"] == 0
    scalar = WeightedGaussianChart((), frozenset({0}), (), (), Fraction(3, 7))
    assert evaluate_chart(scalar)["value"] == Fraction(-3, 7)
    inconsistent = WeightedGaussianChart((), frozenset(), (Affine(0, 1),), ())
    assert evaluate_chart(inconsistent)["value"] == 0

    bad = [
        lambda: evaluate_chart(WeightedGaussianChart((1,), frozenset(), (), ((Fraction(1),),))),
        lambda: evaluate_chart(WeightedGaussianChart((1,), frozenset({3}), (), ((1, 1),))),
        lambda: evaluate_chart(WeightedGaussianChart((3,), frozenset({7}), (), ((1,) * 8,))),
        lambda: evaluate_chart(WeightedGaussianChart((1,), frozenset(), (Affine(2),), ((1, 1),))),
        lambda: evaluate_chart(WeightedGaussianChart((1,), frozenset(), (), ((1, 0.5),))),
        lambda: evaluate_chart(scalar, max_transitions=-1),
        lambda: compile_literal(3, [("CCZ", 0, 0, 2)], 1),
        lambda: compile_literal(3, [("S", 0)], 1),
        lambda: compile_literal(3, [], 8),
        lambda: reorder_blocks(quotient_separation(1), (0, 0, 2)),
    ]
    rejected = sum(must_reject(operation) for operation in bad)
    source = Path(__file__).with_name("controlled_trellis.py")
    return {
        "all_checks_passed": True,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "exhaustive_three_bit_sums": exhaustive_sums,
        "exhaustive_exact_cut_matrix_ranks": exhaustive_cut_ranks,
        "random_direct_sums": random_sums, "random_cut_rank_checks": random_rank_bounds,
        "block_permutation_value_checks": permutation_checks,
        "literal_two_gate_word_parity_comparisons": literal_comparisons,
        "random_four_wire_circuit_comparisons": random_circuits,
        "invalid_inputs_rejected": rejected,
        "strict_character_quotient_improvement": {
            "fixed_g_blocks": 2 * m + 1, "frequency_bits": 3 * (2 * m + 1),
            "max_width": separated["work"]["max_width"],
            "max_unquotiented_width": separated["work"]["max_unquotiented_width"],
            "value": str(separated["value"]), "expected": str(expected),
            "candidate_transitions": separated["work"]["candidate_transitions_inspected"],
            "scope": "A connected fixed-g chart; no circuit-origin claim for this example.",
        },
        "scalable_literal_circuit": {
            "wires": n, "ccz_gates": n - 2, "frequency_bits": 276,
            "value": str(scalable["value"]), "max_width": scalable["work"]["max_width"],
            "max_frontier_states": scalable["work"]["max_frontier_states_actual"],
            "candidate_transitions": scalable["work"]["candidate_transitions_inspected"],
            "planned_transitions": scalable["work"]["candidate_transitions_planned"],
            "physical_statevector_enumerated": False,
            "scope": "Connected one-layer family, already tractable by the inherited E3 theorem.",
        },
        "high_width_easy_target": {
            "identity_circuit_wires": n_identity, "known_exact_value": "1",
            "raw_width": limited["work"]["max_width"],
            "capped_status": limited["status"], "returned_value": limited["value"],
            "transitions_before_cap": limited["work"]["candidate_transitions_inspected"],
            "regrouped_width": regrouped["work"]["max_width"],
            "regrouped_value": str(regrouped["value"]),
        },
        "both_caps_checked_before_expansion": True,
        "scope": "Exact coefficient-tensor rank and capped trellis contraction; no universal width bound.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_checks()
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))

