#!/usr/bin/env python3
"""Exact certified terminal for full-Hadamard/cubic-diagonal layers.

Implements existing E3 thm:layered-transfer and cor:layered-rank, with compact
quadratic Walsh support construction and charged reachable-state expansion.
This is not a universal polynomial-time simulator. It accepts explicit cubic
ANFs and either returns the exact selected parity or raises WorkCapExceeded.
No phase-space enumeration occurs in the production evaluator.

Source: extended_notes/modules/
03_11_circuit_chronology_and_collective_elimination.tex in the pinned PvBQP
corpus. The associated new contribution is an executable terminal interface
for the controlled-chart construction, not a new layered-transfer theorem.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

from controlled_cubic import (
    Affine, Chart, Poly, add, bits, canonical_fourier,
    circuit_expectation_direct, gf2_rank, mul, quadratic_rank,
)


# Historical labels from the original 52/64 simplifier experiment. They are
# frozen here so rerunning that experiment with stronger rewrite rules does
# not silently redefine which original residuals this terminal closes.
BASELINE_RESIDUAL_LAYERS = {
    (first, first, third)
    for first in ("012", "013", "023", "123")
    for third in ("012", "013", "023")
}


class WorkCapExceeded(RuntimeError):
    """The explicitly charged terminal budget was exhausted; no answer given."""


def phase_value(p: Poly, value: int) -> int:
    return sum((value & monomial) == monomial for monomial in p) & 1


def derivative(p: Poly, shift: int) -> Poly:
    """Compute f(x+h)+f(x), using at most seven terms per cubic monomial."""
    out: set[int] = set()
    for monomial in p:
        available = monomial & shift
        subset = available
        while subset:
            term = monomial ^ subset
            if term in out:
                out.remove(term)
            else:
                out.add(term)
            subset = (subset - 1) & available
    return frozenset(out)


def affine_solution(equations: tuple[Affine, ...], n: int):
    """Solve equation.value(x)==0 as offset + span(basis), without enumeration."""
    variable_mask = (1 << n) - 1
    rows = [e.mask | (e.const << n) for e in equations]
    pivot_columns = []
    rank = 0
    for col in range(n):
        pivot = next((j for j in range(rank, len(rows)) if rows[j] >> col & 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for j in range(len(rows)):
            if j != rank and rows[j] >> col & 1:
                rows[j] ^= rows[rank]
        pivot_columns.append(col)
        rank += 1
    if any(not (row & variable_mask) and row >> n & 1 for row in rows):
        return None
    offset = sum(((rows[j] >> n) & 1) << col for j, col in enumerate(pivot_columns))
    pivot_set = set(pivot_columns)
    basis = []
    for free in range(n):
        if free in pivot_set:
            continue
        vector = 1 << free
        for j, col in enumerate(pivot_columns):
            if rows[j] >> free & 1:
                vector ^= 1 << col
        basis.append(vector)
    return offset, tuple(basis), rank


@dataclass(frozen=True)
class QuadraticSpectrum:
    """Compact normalized Walsh transform of one real quadratic sign.

    Support is offset+span(basis), of dimension rank. Every coefficient is
    amplitude*(-1)^sign_phase(frequency). All data have polynomial size.
    """
    n: int
    rank: int
    offset: int
    basis: tuple[int, ...]
    amplitude: Fraction
    sign_phase: Poly
    constraints: tuple[Affine, ...]

    def coefficient(self, frequency: int) -> Fraction:
        if any(eq.value(frequency) for eq in self.constraints):
            return Fraction(0)
        return self.amplitude * (1 - 2 * phase_value(self.sign_phase, frequency))

    def entries(self):
        """Enumerate exactly 2^rank support entries; caller charges this cost."""
        for label in range(1 << self.rank):
            frequency = self.offset
            for i in bits(label):
                frequency ^= self.basis[i]
            yield frequency, self.amplitude * (1 - 2 * phase_value(self.sign_phase, frequency))


def quadratic_spectrum(q: Poly, n: int) -> QuadraticSpectrum:
    """Symbolically eliminate x from 2^-n sum_x (-1)^(q(x)+x.eta).

    eta remains symbolic; solving the resulting affine radical constraints
    constructs the support without inspecting 2^n candidate frequencies.
    """
    if n < 0 or any(m < 0 or m >= (1 << n) or m.bit_count() > 2 for m in q):
        raise ValueError("invalid register or quadratic ANF")
    rank = quadratic_rank(q, n)
    p = add(q, frozenset((1 << i) | (1 << (n + i)) for i in range(n)))
    active = list(range(n))
    amplitude = Fraction(1, 1 << n)
    equations = []
    while active:
        internal_mask = sum(1 << i for i in active)
        edge = next((m for m in sorted(p)
                     if m.bit_count() == 2 and (m & internal_mask) == m), None)
        if edge is not None:
            i, j = list(bits(edge))
            ib, jb = 1 << i, 1 << j
            left = frozenset(m ^ ib for m in p if m & ib and not m & jb)
            right = frozenset(m ^ jb for m in p if m & jb and not m & ib)
            rest = frozenset(m for m in p if not m & (ib | jb))
            p = add(rest, mul(left, right))
            amplitude *= 2
            active.remove(i)
            active.remove(j)
        else:
            i = active.pop()
            ib = 1 << i
            linear = frozenset(m ^ ib for m in p if m & ib)
            p = frozenset(m for m in p if not m & ib)
            mask = 0
            for m in linear:
                mask ^= m
            assert not mask & internal_mask
            equations.append(Affine(mask >> n, int(0 in linear)))
            amplitude *= 2
    assert all(not m & ((1 << n) - 1) for m in p)
    sign = frozenset(m >> n for m in p)
    assert all(m.bit_count() <= 2 for m in sign)
    solution = affine_solution(tuple(equations), n)
    assert solution is not None  # A nonzero sign function has nonempty spectrum.
    offset, basis, constraint_rank = solution
    assert len(basis) == rank and constraint_rank == n - rank
    assert amplitude == Fraction(1, 1 << (rank // 2))
    assert gf2_rank(list(basis)) == rank
    assert all(not eq.value(offset) for eq in equations)
    assert all(not ((eq.mask & v).bit_count() & 1) for eq in equations for v in basis)
    return QuadraticSpectrum(n, rank, offset, basis, amplitude, sign, tuple(equations))


def quadratic_bias(q: Poly, n: int) -> Fraction:
    """Exact normalized quadratic sum, with no frequency-support expansion."""
    if n < 0 or any(m < 0 or m >= (1 << n) or m.bit_count() > 2 for m in q):
        raise ValueError("invalid register or quadratic ANF")
    data = canonical_fourier(Chart(n, q, (), Fraction(1, 1 << n)))
    assert not any(eq.mask for eq in data["constraints"])
    if any(eq.const for eq in data["constraints"]):
        return Fraction(0)
    assert data["q"] in (frozenset(), frozenset({0}))
    return data["gamma"] * (-1 if 0 in data["q"] else 1)


def evaluate_layered(phases: list[Poly], n: int, parity: int, input_bits: int = 0,
                     *, max_nodes: int = 100_000, max_edges: int = 1_000_000) -> dict:
    """Evaluate H D_L H ... D_1 H |input> at one output Z parity exactly.

    The phase list is chronological. Registers are never enumerated. For a
    node (j,h,k), enumerate only the 2^rank quadratic derivative support and
    proceed to (j-1,eta+k,h). Identical states are memoized. The first layer
    is one quadratic Gauss query, regardless of its derivative rank.

    max_nodes and max_edges charge actual distinct states and expanded
    support entries. A cap is checked before expanding a large support.
    """
    if n < 0 or not phases or not (0 <= parity < (1 << n)) or not (0 <= input_bits < (1 << n)):
        raise ValueError("invalid register, phase list, input, or target")
    for phase in phases:
        if any(m < 0 or m >= (1 << n) or m.bit_count() > 3 for m in phase):
            raise ValueError("phases must be explicit Boolean ANFs of degree at most three")
    if max_nodes < 1 or max_edges < 0:
        raise ValueError("invalid work cap")
    memo = {}
    spectra = {}
    edge_count = leaf_gauss_calls = 0
    rank_histogram: dict[int, int] = {}
    root = (len(phases) - 1, parity, 0)
    scheduled = {root}
    pending = [root]
    transitions = {}

    # Build an explicitly capped DAG with an explicit stack. In particular,
    # arbitrarily many rank-zero layers do not consume Python call depth.
    while pending:
        key = pending.pop()
        j, h, k = key
        # All root-reachable states obey this exact real-Pauli compatibility.
        assert not ((h & k).bit_count() & 1)
        if j == 0:
            q = add(derivative(phases[0], h), frozenset(1 << i for i in bits(k)))
            value = quadratic_bias(q, n) * (1 - 2 * ((input_bits & h).bit_count() & 1))
            leaf_gauss_calls += 1
            memo[key] = (value, 1, 0, Fraction(1))
            continue
        spectrum_key = (j, h)
        if spectrum_key not in spectra:
            spectra[spectrum_key] = quadratic_spectrum(derivative(phases[j], h), n)
        spectrum = spectra[spectrum_key]
        support_size = 1 << spectrum.rank
        if support_size > max_edges - edge_count:
            raise WorkCapExceeded(f"support-edge cap {max_edges} exceeded before rank-{spectrum.rank} expansion")
        edge_count += support_size
        rank_histogram[spectrum.rank] = rank_histogram.get(spectrum.rank, 0) + 1
        edges = []
        for frequency, coefficient in spectrum.entries():
            assert not ((frequency & h).bit_count() & 1)
            child = (j - 1, frequency ^ k, h)
            if child not in scheduled:
                if len(scheduled) >= max_nodes:
                    raise WorkCapExceeded(f"distinct-state cap {max_nodes} exceeded")
                scheduled.add(child)
                pending.append(child)
            edges.append((child, coefficient))
        transitions[key] = (spectrum.rank, edges)

    # Every edge strictly decreases j, so this is a topological evaluation.
    for key in sorted(transitions):
        rank, edges = transitions[key]
        value = Fraction(0)
        unfolded_products = 0
        maximum_rank = 0
        frontier_mass = Fraction(0)
        for child, coefficient in edges:
            child_value, child_products, child_rank, child_mass = memo[child]
            value += coefficient * child_value
            unfolded_products += child_products
            maximum_rank = max(maximum_rank, rank + child_rank)
            frontier_mass += abs(coefficient) * child_mass
        assert abs(value) <= 1  # This state is an expectation of a norm-one Pauli.
        memo[key] = (value, unfolded_products, maximum_rank, frontier_mass)

    value, unfolded_products, maximum_rank, frontier_mass = memo[root]
    return {
        "value": value,
        "register_bits": n,
        "diagonal_layers": len(phases),
        "distinct_states": len(scheduled),
        "expanded_support_entries": edge_count,
        "quadratic_spectra_constructed": len(spectra),
        "first_layer_gauss_calls": leaf_gauss_calls,
        "unfolded_terminal_products": unfolded_products,
        "maximum_cumulative_active_rank": maximum_rank,
        "terminal_frontier_absolute_gain": frontier_mass,
        "expanded_rank_histogram": dict(sorted(rank_histogram.items())),
        "source_theorems": ["E3 thm:layered-transfer", "E3 cor:layered-rank"],
    }


def circuit_from_phases(phases: list[Poly], n: int) -> list[tuple]:
    """Literal diagnostic circuit; a constant phase is physically irrelevant."""
    gates = [("H", i) for i in range(n)]
    for phase in phases:
        for monomial in sorted(phase):
            indices = tuple(bits(monomial))
            if indices:
                gates.append(({1: "Z", 2: "CZ", 3: "CCZ"}[len(indices)], *indices))
        gates.extend(("H", i) for i in range(n))
    return gates


def json_ready(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {str(k): json_ready(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [json_ready(v) for v in value]
    return value


def run_checks() -> dict:
    rng = random.Random(512370)
    quadratic_cases = coefficient_checks = 0
    for n in range(8):
        monomials = [0] + [1 << i for i in range(n)] + [sum(1 << i for i in pair) for pair in combinations(range(n), 2)]
        for _ in range(16):
            q = frozenset(m for m in monomials if rng.randrange(2))
            spectrum = quadratic_spectrum(q, n)
            expanded = dict(spectrum.entries())
            assert len(expanded) == 1 << spectrum.rank
            for frequency in range(1 << n):
                direct = Fraction(sum(1 - 2 * (phase_value(q, x) ^ ((x & frequency).bit_count() & 1))
                                      for x in range(1 << n)), 1 << n)
                assert spectrum.coefficient(frequency) == expanded.get(frequency, Fraction(0)) == direct
                coefficient_checks += 1
            assert quadratic_bias(q, n) == spectrum.coefficient(0)
            quadratic_cases += 1

    random_layer_cases = 0
    for _ in range(100):
        n, count = rng.randrange(1, 6), rng.randrange(1, 5)
        monomials = [sum(1 << i for i in selected) for degree in range(4)
                     for selected in combinations(range(n), degree)]
        phases = [frozenset(m for m in monomials if rng.randrange(3) == 0) for _ in range(count)]
        parity, initial = rng.randrange(1 << n), rng.randrange(1 << n)
        result = evaluate_layered(phases, n, parity, initial)
        direct = circuit_expectation_direct(n, circuit_from_phases(phases, n), parity, initial)
        assert result["value"] == direct
        random_layer_cases += 1

    triples = list(combinations(range(4), 3))
    family_records = []
    for sequence in product(triples, repeat=3):
        phases = [frozenset({sum(1 << i for i in triple)}) for triple in sequence]
        result = evaluate_layered(phases, 4, 1, max_nodes=32, max_edges=32)
        direct = circuit_expectation_direct(4, circuit_from_phases(phases, 4), 1)
        assert result["value"] == direct
        assert result["unfolded_terminal_products"] <= 16
        assert result["maximum_cumulative_active_rank"] <= 4
        labels = tuple("".join(map(str, triple)) for triple in sequence)
        old_status = "residual_chart" if labels in BASELINE_RESIDUAL_LAYERS else "exact_scalar"
        family_records.append({"layers": labels, "previous_status": old_status, **result})

    scalable_records = []
    for n in (8, 16, 32, 64):
        first = frozenset(sum(1 << i for i in triple) for triple in combinations(range(n), 3))
        phases = [first, frozenset({0b0111}), frozenset({0b1011})]
        result = evaluate_layered(phases, n, 1, max_nodes=32, max_edges=32)
        assert result["unfolded_terminal_products"] <= 16
        assert result["maximum_cumulative_active_rank"] <= 4
        if n <= 12:
            assert result["value"] == circuit_expectation_direct(n, circuit_from_phases(phases, n), 1)
        scalable_records.append({"first_layer_cubic_monomials": len(first),
                                 "independent_statevector_checked": n <= 12, **result})

    cap_test_passed = False
    try:
        evaluate_layered([frozenset({7})] * 3, 3, 1, max_edges=0)
    except WorkCapExceeded:
        cap_test_passed = True
    assert cap_test_passed
    long_rank_zero = evaluate_layered([frozenset()] * 1501, 1, 1,
                                     max_nodes=1600, max_edges=1600)
    assert long_rank_zero["value"] == 1
    assert long_rank_zero["distinct_states"] == 1501
    assert long_rank_zero["expanded_support_entries"] == 1500
    assert long_rank_zero["maximum_cumulative_active_rank"] == 0
    invalid_spectrum_inputs_rejected = 0
    for q, n in ((frozenset(), -1), (frozenset({-1}), 3),
                 (frozenset({8}), 3), (frozenset({7}), 3)):
        try:
            quadratic_spectrum(q, n)
        except ValueError:
            invalid_spectrum_inputs_rejected += 1
    assert invalid_spectrum_inputs_rejected == 4
    residuals = [r for r in family_records if r["previous_status"] == "residual_chart"]
    assert len(residuals) == 12
    return json_ready({
        "all_checks_passed": True,
        "quadratic_spectrum_cases": quadratic_cases,
        "quadratic_coefficient_comparisons": coefficient_checks,
        "random_layered_statevector_comparisons": random_layer_cases,
        "fixed_family_instances": len(family_records),
        "previous_residuals_closed": len(residuals),
        "baseline_status_source": "Frozen label triples from the original 52/64 controlled-family experiment.",
        "maximum_family_terminal_products": max(r["unfolded_terminal_products"] for r in family_records),
        "maximum_family_active_rank": max(r["maximum_cumulative_active_rank"] for r in family_records),
        "work_cap_rejection_passed": cap_test_passed,
        "long_rank_zero_layer_check": long_rank_zero,
        "invalid_spectrum_inputs_rejected": invalid_spectrum_inputs_rejected,
        "scalable_records": scalable_records,
        "family_records": family_records,
        "interpretation": "An executable interface to the existing E3 exact layered terminal; no universal complexity or novelty claim.",
    })


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not args.check:
        parser.error("use --check to run bounded diagnostics, or import evaluate_layered")
    result = run_checks()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    summary = {k: v for k, v in result.items() if k != "family_records"}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
