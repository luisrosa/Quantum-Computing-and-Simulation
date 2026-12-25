#!/usr/bin/env python3
"""Independent finite checks of the open-conversion and recoding theorems."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

from controlled_cubic import Affine, add, gf2_rank, mul
from controlled_gaussian_kernels import BoundaryKernel
from controlled_rerepresentation import (
    OpenConstraintChart, WorkCapExceeded, convert_near_rank_two, convert_open,
    find_rank_two_core, gaussian_overlap, gaussian_sum_mass, recode_gaussian_sum,
    recognize_gaussian_sum, sample_dyadic_gaussian_sum, simulate_gaussian_returns,
)


def value(poly, point):
    return sum(point & monomial == monomial for monomial in poly) % 2


def direct(chart, boundary):
    return chart.kappa * sum(1 - 2 * value(chart.phase, x | (boundary << chart.internal_bits))
        for x in range(1 << chart.internal_bits)
        if all(not value(q, x | (boundary << chart.internal_bits)) for q in chart.constraints))


def random_phase(rng, n):
    monomials = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    return frozenset(m for m in monomials if rng.randrange(2))


def delta(n, point, coefficient=1):
    return BoundaryKernel(n, support=tuple(Affine(1 << i, (point >> i) & 1) for i in range(n)),
                          kappa=Fraction(coefficient))


def dense_circuit(n, gates, initial=0):
    state = [0] * (1 << n)
    state[initial] = 1
    hadamards = 0
    for gate in gates:
        name, wires = gate[0], gate[1:]
        if name == "H":
            bit = 1 << wires[0]
            state = [state[u & ~bit] + (-1 if u & bit else 1) * state[u | bit] for u in range(1 << n)]
            hadamards += 1
        elif name in ("Z", "CZ", "CCZ"):
            mask = sum(1 << i for i in wires)
            state = [-a if u & mask == mask else a for u, a in enumerate(state)]
        else:
            old, state = state, [0] * (1 << n)
            for u, a in enumerate(old):
                if name == "X":
                    v = u ^ (1 << wires[0])
                elif name == "CNOT":
                    v = u ^ (((u >> wires[0]) & 1) << wires[1])
                elif name == "SWAP":
                    i, j = wires
                    b = ((u >> i) ^ (u >> j)) & 1
                    v = u ^ (b << i) ^ (b << j)
                else:
                    raise AssertionError(name)
                state[v] += a
    return state, hadamards


def must_cap(operation):
    try:
        operation()
    except WorkCapExceeded:
        return
    raise AssertionError("work cap was not enforced")


def core_exhaustive():
    # Enumerate subspaces as complete sets, independently of the production
    # elimination and star/top classification. Alt(F_2^4) has dimension six.
    spaces, frontier = {frozenset({0})}, [frozenset({0})]
    while frontier:
        old = frontier.pop()
        for v in range(1, 64):
            if v in old:
                continue
            new = old | frozenset(x ^ v for x in old)
            if new not in spaces:
                spaces.add(new)
                frontier.append(new)
    assert len(spaces) == 2825
    pairs = tuple(combinations(range(4), 2))

    def rank_at_most_two(form):
        images = set()
        for x in range(16):
            image = 0
            for k, (i, j) in enumerate(pairs):
                if (form >> k) & 1:
                    image ^= ((x >> j) & 1) << i
                    image ^= ((x >> i) & 1) << j
            images.add(image)
        return len(images) <= 4

    decomposable = {v for v in range(64) if rank_at_most_two(v)}
    good = [space for space in spaces if space <= decomposable]
    checks = 0
    for space in spaces:
        current, basis = {0}, []
        for v in sorted(space):
            if v not in current:
                basis.append(v)
                current |= {x ^ v for x in current}
        polars = tuple(frozenset((1 << i) | (1 << j) for k, (i, j) in enumerate(pairs) if (v >> k) & 1)
                       for v in basis)
        r = len(basis)
        best = max(len(g).bit_length() - 1 for g in good if g <= space)
        for c in range(r + 1):
            answer = find_rank_two_core(polars, 4, c)
            assert answer.found == (r - best <= c)
            if answer.found:
                core = [sum(1 << k for k, (i, j) in enumerate(pairs) if ((1 << i) | (1 << j)) in p)
                        for p in answer.core_basis]
                generated = {0}
                for v in core:
                    generated |= {x ^ v for x in generated}
                assert generated <= space and generated <= decomposable
                assert len(core) >= r - c
            checks += 1
    return {"alternating_ambient_dimension": 6, "subspaces": len(spaces),
            "rank_two_subspaces": len(good), "decisions": checks}


def run_checks(exhaustive=False):
    rng = random.Random(20261209)
    open_cases = boundary_checks = near_cases = 0
    for trial in range(120):
        internal, boundary = rng.randrange(4), rng.randrange(4)
        n = internal + boundary
        chart = OpenConstraintChart(internal, boundary, random_phase(rng, n),
            tuple(random_phase(rng, n) for _ in range(rng.randrange(5))),
            Fraction(rng.choice([-3, -1, 0, 1, 5]), 1 << rng.randrange(4)))
        rows = []
        for _ in range(min(2, n)):
            row = rng.randrange(1, 1 << n)
            if gf2_rank(rows + [row]) > len(rows):
                rows.append(row)
        converted = convert_open(chart, slice_rows=rows, max_branches=256)
        for u in range(1 << boundary):
            assert converted.value(u) == direct(chart, u)
            boundary_checks += 1
        assert converted.actual_branches <= 1 << (len(rows) + converted.restricted_polarization_dimension)
        assert converted.boundary_assignments_enumerated == converted.internal_assignments_enumerated == 0
        core, converted = convert_near_rank_two(chart, trial % 3, slice_rows=rows, max_branches=1024)
        if core.found:
            for u in range(1 << boundary):
                assert converted.value(u) == direct(chart, u)
                boundary_checks += 1
            assert len(converted.terms) <= 4 * (1 << (len(rows) + core.actual_defect))
            near_cases += 1
        open_cases += 1

    # A slice mixing retained and internal coordinates must leave exactly the
    # original boundary function. Also retain contradiction and scalar cases.
    explicit = [
        (OpenConstraintChart(1, 2, frozenset(), (frozenset({3, 4}),)), (3,)),
        (OpenConstraintChart(1, 4, frozenset(), (frozenset({1, 6}), frozenset({16, 9}))), (3, 9)),
        (OpenConstraintChart(0, 0, frozenset({0}), (), Fraction(7, 3)), ()),
        (OpenConstraintChart(0, 2, frozenset(), (frozenset({0}),)), (1,)),
    ]
    for chart, rows in explicit:
        result = convert_open(chart, slice_rows=rows)
        for u in range(1 << chart.boundary_bits):
            assert result.value(u) == direct(chart, u)
            boundary_checks += 1
    must_cap(lambda: convert_open(explicit[0][0], max_branches=0))
    must_cap(lambda: find_rank_two_core((frozenset({3}),), 2, 0, max_search_work=0))
    for invalid_dimension in (-1, "3"):
        try:
            find_rank_two_core((), invalid_dimension, 0)
        except ValueError:
            pass
        else:
            raise AssertionError("empty core input bypassed dimension validation")

    # Scalable symbolic case: one common polarization direction across forty
    # live variables, including a boundary direction. No 2**20 table is read.
    constraints = tuple(frozenset({(1 << 20) | (1 << j)}) for j in range(20))
    large = OpenConstraintChart(20, 20, frozenset(), constraints)
    core, result = convert_near_rank_two(large, 0, max_branches=4)
    assert core.found and len(result.terms) <= 2
    assert result.value(0) == 1 << 20 and result.value(1) == 1
    assert result.value((1 << 20) - 1) == 1

    # Coherent cancellation and a singular destination Gram matrix.
    plus = BoundaryKernel(1)
    minus = BoundaryKernel(1, frozenset({1}))
    destination = (delta(1, 0), delta(1, 0))
    recoding = recode_gaussian_sum((plus, minus), destination, boundary_bits=1)
    assert recoding["residual_squared"] == 0
    assert sum(recoding["coefficients"]) == 2
    failed = recode_gaussian_sum((plus,), (delta(1, 0),), boundary_bits=1)
    assert failed["residual_squared"] == 1

    # All ternary-valued functions on two bits, represented by point atoms.
    # Nonzero Gaussian functions there have affine support and constant
    # magnitude; every sign on an affine set of dimension<=2 is quadratic.
    recognition_checks = 0
    for table in product((-1, 0, 1), repeat=4):
        terms = tuple(delta(2, u, a) for u, a in enumerate(table) if a)
        result = recognize_gaussian_sum(terms, boundary_bits=2)
        support = {u for u, a in enumerate(table) if a}
        if not support:
            expected = True
        else:
            base = min(support)
            shifts = {u ^ base for u in support}
            expected = all(a ^ b in shifts for a in shifts for b in shifts)
        assert result["is_gaussian"] == expected
        if expected:
            assert [result["kernel"].value(u) for u in range(4)] == list(table)
        recognition_checks += 1
    cubic = tuple(delta(3, u, -1 if u == 7 else 1) for u in range(8))
    assert not recognize_gaussian_sum(cubic, boundary_bits=3)["is_gaussian"]
    assert recognize_gaussian_sum((plus, minus), boundary_bits=1)["is_gaussian"]
    for _ in range(45):
        n = rng.randrange(1, 6)
        atom = BoundaryKernel(n, random_phase(rng, n),
            tuple(Affine(rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(3))),
            Fraction(rng.choice([-3, 1, 5]), 4))
        noise = BoundaryKernel(n, random_phase(rng, n), kappa=Fraction(3, 7))
        neg = BoundaryKernel(n, noise.phase, noise.support, -noise.kappa)
        result = recognize_gaussian_sum((atom, noise, neg), boundary_bits=n)
        assert result["is_gaussian"]
        for u in range(1 << n):
            assert result["kernel"].value(u) == atom.value(u)
        recognition_checks += 1

    # Exact literal circuit comparisons use independently updated dense integer
    # amplitudes, with a single recorded 2**H probability denominator.
    circuit_checks = ticket_checks = 0
    for trial in range(24):
        n, gates = 3, []
        for _ in range(10):
            name = rng.choice(("H", "X", "Z", "CZ", "CNOT", "SWAP", "CCZ"))
            arity = 3 if name == "CCZ" else 2 if name in ("CZ", "CNOT", "SWAP") else 1
            gates.append((name, *rng.sample(range(n), arity)))
        parity, initial = rng.randrange(8), rng.randrange(8)
        result = simulate_gaussian_returns(n, gates, max_ccz_gap=10, parity=parity, input_bits=initial)
        state, h = dense_circuit(n, gates, initial)
        expected = Fraction(sum(a * a * (-1 if (u & parity).bit_count() % 2 else 1)
                                for u, a in enumerate(state)), 1 << h)
        assert result["value"] == expected and result["hadamards"] == h
        assert [sum(t.value(u) for t in result["terms"]) for u in range(8)] == state
        if h <= 6:
            counts = Counter(sample_dyadic_gaussian_sum(result["terms"], boundary_bits=n,
                               denominator_bits=h, ticket=t) for t in range(1 << h))
            assert [counts[u] for u in range(8)] == [a * a for a in state]
            ticket_checks += 1 << h
        circuit_checks += 1
    # Many non-Clifford gates, automatic repeated returns, and a sound cap.
    cycles = [("H", i) for i in range(3)] + [("CCZ", 0, 1, 2)] * 12
    result = simulate_gaussian_returns(3, cycles, max_ccz_gap=2)
    assert result["status"] == "exact" and len(result["returns"]) == 6 and result["max_atoms"] <= 4
    rejected = simulate_gaussian_returns(3, cycles, max_ccz_gap=1)
    assert rejected["status"] == "unresolved" and rejected["certified_gap_lower_bound"] == 2
    assert result["actual_return_gap"] == 2
    summary = {"open_random_cases": open_cases, "near_core_successes": near_cases,
               "pointwise_boundary_comparisons": boundary_checks,
               "symbolic_large_boundary_bits": 20, "one_gaussian_recognition_cases": recognition_checks + 2,
               "literal_circuit_comparisons": circuit_checks, "dyadic_tickets_checked": ticket_checks,
               "repeated_gaussian_returns": len(result["returns"]), "work_caps_checked": True}
    if exhaustive:
        summary["exhaustive_core_recognition"] = core_exhaustive()
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive-cores", action="store_true")
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    results = run_checks(arguments.exhaustive_cores)
    if arguments.output:
        arguments.output.parent.mkdir(parents=True, exist_ok=True)
        arguments.output.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))
