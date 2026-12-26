#!/usr/bin/env python3
"""Exact frontier contraction of weighted Gaussian coefficient tensors.

A literal H,Z,CZ,CCZ circuit is compiled to its fixed eight-entry Fourier
tables.  At each declared block cut, the Gaussian backbone has computable
matrix rank 2**width.  A trellis retains a viable affine syndrome and a
future character modulo the future constraint row space.

All arithmetic is exact Fraction.  Width and transition caps are checked
before any frontier expansion.  Rejection returns no numerical answer.
This is a parameterized exact algorithm, not a universal small-width claim.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable

from controlled_cubic import (
    Affine, Poly, add, bits, gf2_rank, substitute,
    canonical_fourier, compile_circuit as _compile_circuit,
)
from controlled_layered import affine_solution


def _basis(vectors: Iterable[int]) -> tuple[int, ...]:
    pivots = {}
    for original in vectors:
        vector = original
        while vector:
            pivot = vector.bit_length() - 1
            if pivot in pivots:
                vector ^= pivots[pivot]
            else:
                pivots[pivot] = vector
                break
    return tuple(pivots[p] for p in sorted(pivots))


def _parity(value: int) -> int:
    return value.bit_count() & 1


def _phase_value(phase: Poly, value: int) -> int:
    return sum((value & m) == m for m in phase) & 1


def _rational(value) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise ValueError("coefficients must be exact rationals")
    return Fraction(value)


@dataclass(frozen=True)
class WeightedGaussianChart:
    block_sizes: tuple[int, ...]
    phase: Poly
    constraints: tuple[Affine, ...]
    tables: tuple[tuple[Fraction, ...], ...]
    kappa: Fraction = Fraction(1)

    @property
    def n(self) -> int:
        return sum(self.block_sizes)

    def validate(self) -> None:
        if (len(self.tables) != len(self.block_sizes)
                or any(not isinstance(k, int) or k < 0 for k in self.block_sizes)):
            raise ValueError("invalid block dimensions")
        n = self.n
        if not isinstance(self.phase, frozenset) or any(
                not isinstance(m, int) or m < 0 or m.bit_length() > n or m.bit_count() > 2
                for m in self.phase):
            raise ValueError("phase must be a quadratic Boolean ANF")
        for q in self.constraints:
            if (not isinstance(q, Affine) or not isinstance(q.mask, int) or q.mask < 0
                    or q.mask.bit_length() > n or q.const not in (0, 1)):
                raise ValueError("invalid affine constraint")
        for size, table in zip(self.block_sizes, self.tables):
            if len(table) != 1 << size:
                raise ValueError("every local table must be explicit and complete")
            for value in table:
                _rational(value)
        _rational(self.kappa)


class _LinearMap:
    """Binary map with a linear image section and dual-compatible kernel basis.

    Columns are visited in ascending order.  Selected columns define the
    section; each dependent column gives a kernel vector with one new free
    coordinate.  A character lift supported only on those free coordinates
    annihilates the section.
    """
    def __init__(self, rows: tuple[int, ...], n: int):
        self.rows, self.n = rows, n
        self.image_pivots: dict[int, tuple[int, int]] = {}
        kernel, free = [], []
        for j in range(n):
            image = sum(((row >> j) & 1) << i for i, row in enumerate(rows))
            preimage = 1 << j
            while image:
                pivot = image.bit_length() - 1
                if pivot not in self.image_pivots:
                    self.image_pivots[pivot] = (image, preimage)
                    break
                old_image, old_preimage = self.image_pivots[pivot]
                image ^= old_image
                preimage ^= old_preimage
            if not image:
                kernel.append(preimage)
                free.append(j)
        self.kernel, self.free_positions = tuple(kernel), tuple(free)
        self.rank = len(self.image_pivots)
        assert self.rank + len(self.kernel) == n

    def apply(self, value: int) -> int:
        return sum(_parity(row & value) << i for i, row in enumerate(self.rows))

    def section(self, image: int) -> int | None:
        preimage = 0
        while image:
            pivot = image.bit_length() - 1
            if pivot not in self.image_pivots:
                return None
            row, original = self.image_pivots[pivot]
            image ^= row
            preimage ^= original
        return preimage

    def character(self, covector: int) -> int:
        return sum(_parity(covector & vector) << i for i, vector in enumerate(self.kernel))

    def lift(self, character: int) -> int:
        return sum(((character >> i) & 1) << free
                   for i, free in enumerate(self.free_positions))


def reorder_blocks(chart: WeightedGaussianChart, order: tuple[int, ...]) -> WeightedGaussianChart:
    """Permute summation blocks, not physical circuit gates."""
    chart.validate()
    count = len(chart.block_sizes)
    if len(order) != count or set(order) != set(range(count)):
        raise ValueError("order must be a permutation of all block indices")
    starts, cursor = [], 0
    for size in chart.block_sizes:
        starts.append(cursor)
        cursor += size
    images = [None] * chart.n
    cursor = 0
    for old in order:
        for j in range(chart.block_sizes[old]):
            images[starts[old] + j] = Affine(1 << (cursor + j))
        cursor += chart.block_sizes[old]
    result = WeightedGaussianChart(
        tuple(chart.block_sizes[i] for i in order),
        substitute(chart.phase, images),
        tuple(q.compose(images) for q in chart.constraints),
        tuple(chart.tables[i] for i in order), _rational(chart.kappa))
    result.validate()
    return result


def _prepare(chart: WeightedGaussianChart) -> dict:
    chart.validate()
    n = chart.n
    if not chart.kappa:
        return {"early_zero": "zero_scalar"}
    if any(not any(table) for table in chart.tables):
        return {"early_zero": "zero_local_table"}
    solution = affine_solution(chart.constraints, n)
    if solution is None:
        return {"early_zero": "inconsistent_affine_support"}
    offset = solution[0]
    rows = _basis(q.mask for q in chart.constraints)
    full = _LinearMap(rows, n)
    images = [Affine(1 << j, (offset >> j) & 1) for j in range(n)]
    phase = substitute(chart.phase, images)
    scalar = _rational(chart.kappa) * (-1 if 0 in phase else 1)
    phase = phase - frozenset({0})
    tables, starts, cursor = [], [0], 0
    for size, table in zip(chart.block_sizes, chart.tables):
        shift = (offset >> cursor) & ((1 << size) - 1)
        tables.append(tuple(_rational(table[value ^ shift]) for value in range(1 << size)))
        cursor += size
        starts.append(cursor)
    polar = [0] * n
    for monomial in phase:
        if monomial.bit_count() == 2:
            i, j = tuple(bits(monomial))
            polar[i] ^= 1 << j
            polar[j] ^= 1 << i
    cuts, profiles = [], []
    nonzero_tables = all(all(table) for table in tables)
    for cut_number, cut in enumerate(starts):
        prefix_mask = (1 << cut) - 1
        past = _LinearMap(tuple(row & prefix_mask for row in rows), cut)
        future = _LinearMap(tuple(row >> cut for row in rows), n - cut)

        def cross(vector):
            out = 0
            for i in bits(vector):
                out ^= polar[i] >> cut
            return out

        character_rank = gf2_rank([future.character(cross(v)) for v in past.kernel])
        syndrome_width = past.rank + future.rank - full.rank
        width = syndrome_width + character_rank
        viable_basis = _basis(v & prefix_mask for v in full.kernel)
        unquotiented = gf2_rank([full.apply(v) | (cross(v) << len(rows))
                                for v in viable_basis])
        direct_rank = gf2_rank([full.apply(v) | (future.character(cross(v)) << len(rows))
                               for v in viable_basis])
        assert direct_rank == width and width >= 0
        profile = {
            "cut": cut_number, "prefix_bits": cut, "future_bits": n - cut,
            "constraint_rank": full.rank, "prefix_constraint_rank": past.rank,
            "future_constraint_rank": future.rank,
            "syndrome_width": syndrome_width, "character_width": character_rank,
            "width": width, "unquotiented_width": unquotiented,
            "state_bound": 1 << width, "gaussian_cut_matrix_rank": 1 << width,
            "weighted_cut_rank_exact": nonzero_tables,
        }
        cuts.append(future)
        profiles.append(profile)
    planned = sum(profiles[j]["state_bound"] * len(table)
                  for j, table in enumerate(tables))
    return {
        "early_zero": None, "offset": offset, "rows": rows, "phase": phase,
        "scalar": scalar, "tables": tuple(tables), "starts": tuple(starts),
        "polar": tuple(polar), "cuts": tuple(cuts), "profiles": profiles,
        "planned_transitions": planned, "all_table_entries_nonzero": nonzero_tables,
    }


def cut_profile(chart: WeightedGaussianChart) -> dict:
    """Compute exact Gaussian cut ranks in polynomial work, without a trellis."""
    plan = _prepare(chart)
    if plan["early_zero"]:
        return {"zero_certificate": plan["early_zero"], "profiles": [],
                "max_width": 0, "planned_transitions": 0}
    return {"zero_certificate": None, "profiles": plan["profiles"],
            "max_width": max(p["width"] for p in plan["profiles"]),
            "max_unquotiented_width": max(p["unquotiented_width"] for p in plan["profiles"]),
            "planned_transitions": plan["planned_transitions"],
            "all_table_entries_nonzero": plan["all_table_entries_nonzero"]}


def contract_prefix(chart: WeightedGaussianChart, cut: int, *,
                    max_frontier_states: int = 65536, max_transitions: int = 1000000) -> dict:
    """Prepare all cut maps, then merge signed rows up to the supplied cut.

    State and transition caps are checked only for the exact portion. The
    returned plan contains exact linear maps for decoding the residual rows.
    """
    for cap in (max_frontier_states, max_transitions):
        if not isinstance(cap, int) or cap < 0:
            raise ValueError("work caps must be nonnegative integers")
    if not isinstance(cut, int) or not 0 <= cut <= len(chart.tables):
        raise ValueError("cut must be a complete-block boundary")
    plan = _prepare(chart)
    if plan["early_zero"]:
        return {"status": "exact", "value": Fraction(0), "reason": plan["early_zero"],
                "profiles": [], "work": {"candidate_transitions_inspected": 0,
                "candidate_transitions_planned": 0, "global_assignment_loop": False}}
    profiles = plan["profiles"][:cut + 1]
    planned = sum(profiles[j]["state_bound"] * len(table)
                  for j, table in enumerate(plan["tables"][:cut]))
    work = {
        "candidate_transitions_planned": planned,
        "candidate_transitions_inspected": 0,
        "max_width": max(p["width"] for p in profiles),
        "max_unquotiented_width": max(p["unquotiented_width"] for p in profiles),
        "max_frontier_states_bound": max(p["state_bound"] for p in profiles),
        "max_frontier_states_actual": 0, "retained_frontier_counts": [],
        "frontier_state_cap": max_frontier_states, "transition_cap": max_transitions,
        "caps_are_conservative": True, "global_assignment_loop": False,
    }
    reason = ("frontier_state_cap" if work["max_frontier_states_bound"] > max_frontier_states
              else "transition_cap" if planned > max_transitions else None)
    if reason:
        return {"status": "unresolved", "value": None, "reason": reason,
                "profiles": profiles, "work": work}
    current = {(0, 0): Fraction(1)}
    work["retained_frontier_counts"].append(1)
    work["max_frontier_states_actual"] = 1
    for j, (size, table) in enumerate(zip(chart.block_sizes, plan["tables"][:cut])):
        start, end = plan["starts"][j:j + 2]
        now, later = plan["cuts"][j:j + 2]
        local_mask = (1 << size) - 1
        local_phase = frozenset(m >> start for m in plan["phase"]
                               if m >> start and not m & ((1 << start) - 1) and not m >> end)
        phase_values = tuple(_phase_value(local_phase, v) for v in range(1 << size))
        block_map = _LinearMap(tuple((row >> start) & local_mask for row in plan["rows"]), size)
        cross_values = []
        for value in range(1 << size):
            cross = 0
            for bit in bits(value):
                cross ^= plan["polar"][start + bit] >> end
            cross_values.append(cross)
        following = {}
        for (syndrome, character), coefficient in current.items():
            lifted = now.lift(character)
            local_character = lifted & local_mask
            remaining_character = lifted >> size
            for value, weight in enumerate(table):
                work["candidate_transitions_inspected"] += 1
                if not weight:
                    continue
                new_syndrome = syndrome ^ block_map.apply(value)
                section = later.section(new_syndrome)
                if section is None:
                    continue
                raw_character = remaining_character ^ cross_values[value]
                new_character = later.character(raw_character)
                sign_bit = (phase_values[value] ^ _parity(local_character & value)
                            ^ _parity(raw_character & section))
                contribution = coefficient * weight * (1 - 2 * sign_bit)
                key = new_syndrome, new_character
                following[key] = following.get(key, Fraction(0)) + contribution
        current = {key: value for key, value in following.items() if value}
        assert len(current) <= profiles[j + 1]["state_bound"]
        work["retained_frontier_counts"].append(len(current))
        work["max_frontier_states_actual"] = max(work["max_frontier_states_actual"], len(current))
    assert work["candidate_transitions_inspected"] <= planned
    return {"status": "prefix", "profiles": profiles, "work": work,
            "frontier": current, "plan": plan}


def evaluate_chart(chart: WeightedGaussianChart, *,
                   max_frontier_states: int = 65536,
                   max_transitions: int = 1000000) -> dict:
    """Exact trellis contraction, with conservative caps checked before expansion.

    The cap uses the certified 2**width frontier bound, even if cancellations
    would make the actually reached dictionary smaller.  Such rejection is
    unresolved, not a numerical zero or an algorithmic lower bound.
    """
    result = contract_prefix(chart, len(chart.tables),
                             max_frontier_states=max_frontier_states,
                             max_transitions=max_transitions)
    if result["status"] != "prefix":
        return result
    plan, current = result["plan"], result["frontier"]
    work, profiles = result["work"], result["profiles"]
    assert set(current) <= {(0, 0)}
    value = plan["scalar"] * current.get((0, 0), Fraction(0))
    return {"status": "exact", "value": value, "reason": "gaussian_character_trellis",
            "profiles": profiles, "work": work,
            "affine_origin": plan["offset"], "normalized_scalar": plan["scalar"],
            "all_table_entries_nonzero": plan["all_table_entries_nonzero"]}


def fixed_g_table() -> tuple[Fraction, ...]:
    return tuple(Fraction(3, 4) if v == 0
                 else Fraction((-1) ** (v.bit_count() + 1), 4) for v in range(8))


def compile_literal(n_wires: int, gates: Iterable[tuple], parity: int, *,
                    input_bits: int = 0,
                    block_order: tuple[int, ...] | None = None) -> tuple[WeightedGaussianChart, dict]:
    """Uniform literal-circuit constructor; no nonlinear frames are supplied.

    The default factor order is (ket gate 1, bra gate 1, ket gate 2, ...).
    This reorders summation blocks only; circuit chronology is already retained
    in the compiled phase and affine constraints.
    """
    if not isinstance(n_wires, int) or n_wires < 0:
        raise ValueError("invalid wire count")
    for value in (parity, input_bits):
        if not isinstance(value, int) or value < 0 or value.bit_length() > n_wires:
            raise ValueError("input/readout mask lies outside the register")
    gates = list(gates)
    arities = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    for gate in gates:
        if not isinstance(gate, tuple) or not gate:
            raise ValueError("gates must be nonempty tuples")
        kind, *indices = gate
        if (kind not in arities or len(indices) != arities[kind]
                or len(set(indices)) != len(indices)
                or any(not isinstance(i, int) or i < 0 or i >= n_wires for i in indices)):
            raise ValueError("invalid literal gate")
    primal, metadata = _compile_circuit(n_wires, gates, parity, input_bits)
    dual = canonical_fourier(primal)
    count = metadata["ccz"]
    default_order = tuple(i for j in range(count) for i in (j, count + j))
    order = default_order if block_order is None else tuple(block_order)
    chart = WeightedGaussianChart((3,) * dual["blocks"], dual["q"],
                                 tuple(dual["constraints"]),
                                 (fixed_g_table(),) * dual["blocks"], dual["gamma"])
    chart = reorder_blocks(chart, order)
    assert chart.kappa == 1
    metadata = {**metadata, "frequency_blocks": dual["blocks"], "frequency_bits": chart.n,
                "block_order": order, "literal_gate_count": len(gates),
                "outer_scalar_before_phase_constant": str(chart.kappa)}
    return chart, metadata


def evaluate_circuit(n_wires: int, gates: Iterable[tuple], parity: int, *,
                     input_bits: int = 0, block_order: tuple[int, ...] | None = None,
                     max_frontier_states: int = 65536,
                     max_transitions: int = 1000000) -> dict:
    chart, metadata = compile_literal(n_wires, gates, parity, input_bits=input_bits,
                                      block_order=block_order)
    result = evaluate_chart(chart, max_frontier_states=max_frontier_states,
                            max_transitions=max_transitions)
    result["circuit_compiler"] = metadata
    return result

