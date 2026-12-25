#!/usr/bin/env python3
"""Exact selected-observable propagation on a circuit-derived Pauli quotient.

The literal H,Z,CZ,CCZ word supplies signed commuting triples in one Clifford
frame.  At cut j, all earlier triples preserve the affine computational code
span{|input+v>: v in V_j}, where V_j is their X-label span.  Restriction to
that code kills impossible shifts and merges diagonal characters that act
identically there, with the Pauli multiplication phase retained.

Polynomial preprocessing computes affine Pauli support enclosures and their
quotient dimensions.  Conservative state/transition caps precede expansion.
Every retained coefficient is an exact Fraction.  This is a constructive
specialization of the existing E4 reachable-code projection interface, not
a universal bound on the resulting width.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable

from controlled_cubic import Affine, bits, gf2_rank
from controlled_layered import affine_solution


def _parity(value: int) -> int:
    return value.bit_count() & 1


def _xor_basis(basis: tuple[int, ...], coordinates: int) -> int:
    out = 0
    for i in bits(coordinates):
        out ^= basis[i]
    return out


def _rref_basis(vectors: Iterable[int]) -> tuple[int, ...]:
    """Canonical highest-pivot reduced basis of a binary subspace."""
    pivots: dict[int, int] = {}
    for original in vectors:
        vector = original
        while vector:
            pivot = vector.bit_length() - 1
            if pivot in pivots:
                vector ^= pivots[pivot]
            else:
                pivots[pivot] = vector
                break
    for pivot in sorted(pivots):
        row = pivots[pivot]
        for other in sorted(pivots):
            if other != pivot and ((pivots[other] >> pivot) & 1):
                pivots[other] ^= row
    return tuple(pivots[p] for p in sorted(pivots))


@dataclass(frozen=True)
class SignedPauli:
    """The operator i**eta X**u Z**z, with X factors before Z factors."""
    u: int
    z: int
    eta: int = 0

    def validate(self, n: int) -> None:
        if (not isinstance(n, int) or n < 0
                or any(not isinstance(v, int) or v < 0 or v.bit_length() > n
                       for v in (self.u, self.z))
                or not isinstance(self.eta, int) or self.eta not in range(4)
                or (self.eta & 1) != _parity(self.u & self.z)):
            raise ValueError("invalid signed Hermitian Pauli")

    def label(self, n: int) -> int:
        return self.u | (self.z << n)


def _multiply(left: SignedPauli, right: SignedPauli) -> SignedPauli:
    return SignedPauli(left.u ^ right.u, left.z ^ right.z,
                       (left.eta + right.eta + 2 * _parity(left.z & right.u)) % 4)


def _omega(left: SignedPauli, right: SignedPauli) -> int:
    return _parity((left.u & right.z) ^ (left.z & right.u))


def _omega_labels(left: int, right: int, n: int) -> int:
    mask = (1 << n) - 1
    return _parity(((left & mask) & (right >> n))
                   ^ ((left >> n) & (right & mask)))


def _ccz_pullback(axes: tuple[SignedPauli, SignedPauli, SignedPauli],
                  pauli: SignedPauli) -> tuple[tuple[Fraction, SignedPauli], ...]:
    """Exact one- or four-term conjugation by a transported CCZ reflection."""
    h = sum(_omega(axis, pauli) << i for i, axis in enumerate(axes))
    if not h:
        return ((Fraction(1), pauli),)
    result = [(Fraction(1, 2), pauli)]
    for selection in range(1, 8):
        if _parity(selection & h):
            continue
        product = SignedPauli(0, 0)
        for i in bits(selection):
            product = _multiply(product, axes[i])
        coefficient = Fraction(-1 if not _parity(selection) else 1, 2)
        result.append((coefficient, _multiply(pauli, product)))
    assert len(result) == 4
    return tuple(result)


class _BinarySpace:
    """A binary X-label subspace and a phase-correct code encoding."""
    def __init__(self, n: int, vectors: Iterable[int]):
        self.n = n
        self.basis = _rref_basis(vectors)
        self.dimension = len(self.basis)
        self.pivots = tuple(v.bit_length() - 1 for v in self.basis)
        self.pivot_to_index = {p: i for i, p in enumerate(self.pivots)}
        assert all(_parity(v & (1 << p)) == int(i == j)
                   for i, v in enumerate(self.basis)
                   for j, p in enumerate(self.pivots))

    def coordinates(self, value: int) -> int | None:
        out = 0
        while value:
            pivot = value.bit_length() - 1
            index = self.pivot_to_index.get(pivot)
            if index is None:
                return None
            value ^= self.basis[index]
            out ^= 1 << index
        return out

    def restrict_character(self, z: int) -> int:
        return sum(_parity(z & vector) << i for i, vector in enumerate(self.basis))

    def quotient_label(self, label: int) -> int:
        u, z = label & ((1 << self.n) - 1), label >> self.n
        alpha = self.coordinates(u)
        if alpha is None:
            raise ValueError("label shift is outside the code")
        return alpha | (self.restrict_character(z) << self.dimension)

    def project(self, pauli: SignedPauli, input_bits: int):
        """Return (logical label, sign), or None for a zero restricted operator."""
        alpha = self.coordinates(pauli.u)
        if alpha is None:
            return None
        beta = self.restrict_character(pauli.z)
        logical_phase = (alpha & beta).bit_count() % 4
        exponent = (pauli.eta - logical_phase
                    + 2 * _parity(pauli.z & input_bits)) % 4
        assert exponent in (0, 2)
        return (alpha, beta), (1 if exponent == 0 else -1)

    def lift(self, key: tuple[int, int], input_bits: int) -> SignedPauli:
        """Deterministic signed physical lift of a positive logical Pauli."""
        alpha, beta = key
        u = _xor_basis(self.basis, alpha)
        z = sum(((beta >> i) & 1) << p for i, p in enumerate(self.pivots))
        eta = ((alpha & beta).bit_count() + 2 * _parity(z & input_bits)) % 4
        result = SignedPauli(u, z, eta)
        assert self.project(result, input_bits) == (key, 1)
        return result

    def annihilator_basis(self) -> tuple[int, ...]:
        solution = affine_solution(tuple(Affine(v) for v in self.basis), self.n)
        assert solution is not None and solution[0] == 0
        return solution[1]


@dataclass(frozen=True)
class CompiledPauliCircuit:
    n_wires: int
    input_bits: int
    target: SignedPauli
    triples: tuple[tuple[SignedPauli, SignedPauli, SignedPauli], ...]
    literal_gate_count: int


def compile_literal(n_wires: int, gates: Iterable[tuple], parity: int, *,
                    input_bits: int = 0) -> CompiledPauliCircuit:
    """Build the interaction-picture CCZ triples directly from the literal word."""
    if not isinstance(n_wires, int) or n_wires < 0:
        raise ValueError("invalid wire count")
    for value in (input_bits, parity):
        if not isinstance(value, int) or value < 0 or value.bit_length() > n_wires:
            raise ValueError("input/readout mask lies outside the register")
    gates = list(gates)
    arities = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    for gate in gates:
        if not isinstance(gate, tuple) or not gate:
            raise ValueError("gates must be nonempty tuples")
        kind, *indices = gate
        if (not isinstance(kind, str) or kind not in arities or len(indices) != arities[kind]
                or any(not isinstance(i, int) or i < 0 or i >= n_wires for i in indices)
                or len(set(indices)) != len(indices)):
            raise ValueError("invalid literal gate")
    xs = [SignedPauli(1 << i, 0) for i in range(n_wires)]
    zs = [SignedPauli(0, 1 << i) for i in range(n_wires)]
    triples = []
    for kind, *indices in gates:
        if kind == "H":
            i = indices[0]
            xs[i], zs[i] = zs[i], xs[i]
        elif kind == "Z":
            i = indices[0]
            p = xs[i]
            xs[i] = SignedPauli(p.u, p.z, (p.eta + 2) % 4)
        elif kind == "CZ":
            i, j = indices
            old_i, old_j = xs[i], xs[j]
            xs[i] = _multiply(old_i, zs[j])
            xs[j] = _multiply(zs[i], old_j)
        else:
            triple = tuple(zs[i] for i in indices)
            assert len(triple) == 3
            assert not any(_omega(triple[i], triple[j])
                           for i in range(3) for j in range(i))
            assert gf2_rank([p.label(n_wires) for p in triple]) == 3
            triples.append(triple)
    target = SignedPauli(0, 0)
    for i in bits(parity):
        target = _multiply(target, zs[i])
    target.validate(n_wires)
    return CompiledPauliCircuit(n_wires, input_bits, target, tuple(triples), len(gates))


@dataclass(frozen=True)
class _AffineLabels:
    origin: int
    directions: tuple[int, ...]


def _restrict_affine_labels(space: _AffineLabels, equations: tuple[Affine, ...]):
    solution = affine_solution(equations, len(space.directions))
    if solution is None:
        return None
    origin = space.origin ^ _xor_basis(space.directions, solution[0])
    directions = tuple(_xor_basis(space.directions, v) for v in solution[1])
    return _AffineLabels(origin, _rref_basis(directions))


def _pullback_hull(space: _AffineLabels, triple, n: int) -> _AffineLabels:
    labels = tuple(axis.label(n) for axis in triple)
    pieces = []
    for h in range(8):
        equations = tuple(
            Affine(sum(_omega_labels(axis, v, n) << k
                       for k, v in enumerate(space.directions)),
                   _omega_labels(axis, space.origin, n) ^ ((h >> i) & 1))
            for i, axis in enumerate(labels))
        restricted = _restrict_affine_labels(space, equations)
        if restricted is None:
            continue
        directions = list(restricted.directions)
        if h:
            directions.extend(_xor_basis(labels, choice) for choice in range(1, 8)
                              if not _parity(choice & h))
        pieces.append(_AffineLabels(restricted.origin, _rref_basis(directions)))
    assert pieces
    origin = pieces[0].origin
    directions = []
    for piece in pieces:
        directions.extend(piece.directions)
        directions.append(piece.origin ^ origin)
    return _AffineLabels(origin, _rref_basis(directions))


def _prepare(compiled: CompiledPauliCircuit) -> dict:
    n, triples = compiled.n_wires, compiled.triples
    spaces, prefix_vectors = [_BinarySpace(n, ())], []
    for triple in triples:
        prefix_vectors.extend(p.u for p in triple)
        spaces.append(_BinarySpace(n, prefix_vectors))
    m = len(triples)
    hulls = [None] * (m + 1)
    hulls[m] = _AffineLabels(compiled.target.label(n), ())
    for j in range(m, 0, -1):
        hulls[j - 1] = _pullback_hull(hulls[j], triples[j - 1], n)
    profiles = []
    early_zero = None
    mask = (1 << n) - 1
    for j, (code, hull) in enumerate(zip(spaces, hulls)):
        equations = tuple(
            Affine(sum(_parity(check & (v & mask)) << k
                       for k, v in enumerate(hull.directions)),
                   _parity(check & (hull.origin & mask)))
            for check in code.annihilator_basis())
        viable = _restrict_affine_labels(hull, equations)
        if viable is None:
            early_zero = "empty_code_support_intersection"
            profiles.append({"cut": j, "empty": True, "state_bound": 0,
                             "code_qubits": code.dimension,
                             "suffix_hull_dimension": len(hull.directions)})
            continue
        width = gf2_rank([code.quotient_label(v) for v in viable.directions])
        corridor = len(viable.directions)
        profiles.append({
            "cut": j, "empty": False, "code_qubits": code.dimension,
            "suffix_hull_dimension": len(hull.directions),
            "unquotiented_corridor_width": corridor,
            "invisible_diagonal_dimension": corridor - width,
            "quotient_width": width, "state_bound": 1 << width,
        })
    planned = 0 if early_zero else 4 * sum(p["state_bound"] for p in profiles[1:])
    return {"early_zero": early_zero, "spaces": tuple(spaces),
            "profiles": profiles, "planned_transitions": planned}


def frontier_profile(n_wires: int, gates: Iterable[tuple], parity: int, *,
                     input_bits: int = 0) -> dict:
    """Compute all support and quotient ranks without expanding a dictionary."""
    compiled = compile_literal(n_wires, gates, parity, input_bits=input_bits)
    plan = _prepare(compiled)
    return {
        "zero_certificate": plan["early_zero"], "profiles": plan["profiles"],
        "planned_transitions": plan["planned_transitions"],
        "max_quotient_width": max((p.get("quotient_width", 0) for p in plan["profiles"]), default=0),
        "max_unquotiented_corridor_width": max(
            (p.get("unquotiented_corridor_width", 0) for p in plan["profiles"]), default=0),
        "ccz_count": len(compiled.triples), "literal_gate_count": compiled.literal_gate_count,
    }


def evaluate_circuit(n_wires: int, gates: Iterable[tuple], parity: int, *,
                     input_bits: int = 0,
                     max_frontier_states: int = 65536,
                     max_transitions: int = 1000000) -> dict:
    """Exact rational expectation, or a sound unresolved result before expansion."""
    for cap in (max_frontier_states, max_transitions):
        if not isinstance(cap, int) or cap < 0:
            raise ValueError("work caps must be nonnegative integers")
    compiled = compile_literal(n_wires, gates, parity, input_bits=input_bits)
    plan = _prepare(compiled)
    profiles = plan["profiles"]
    work = {
        "candidate_transitions_planned": plan["planned_transitions"],
        "candidate_transitions_inspected": 0,
        "max_frontier_states_bound": max(p["state_bound"] for p in profiles),
        "max_frontier_states_actual": 0,
        "max_quotient_width": max(p.get("quotient_width", 0) for p in profiles),
        "max_unquotiented_corridor_width": max(
            p.get("unquotiented_corridor_width", 0) for p in profiles),
        "retained_frontier_counts_backward": [],
        "coefficient_l1_backward": [], "coefficient_squared_mass_backward": [],
        "frontier_state_cap": max_frontier_states, "transition_cap": max_transitions,
        "caps_are_conservative": True, "global_assignment_loop": False,
    }
    metadata = {"n_wires": n_wires, "ccz_count": len(compiled.triples),
                "literal_gate_count": compiled.literal_gate_count,
                "normal_form_axes": 3 * len(compiled.triples)}
    if plan["early_zero"]:
        return {"status": "exact", "value": Fraction(0), "reason": plan["early_zero"],
                "profiles": profiles, "work": work, "circuit_compiler": metadata}
    reason = ("frontier_state_cap" if work["max_frontier_states_bound"] > max_frontier_states
              else "transition_cap" if plan["planned_transitions"] > max_transitions else None)
    if reason:
        return {"status": "unresolved", "value": None, "reason": reason,
                "profiles": profiles, "work": work, "circuit_compiler": metadata}
    spaces = plan["spaces"]
    initial = spaces[-1].project(compiled.target, input_bits)
    assert initial is not None
    current = {initial[0]: Fraction(initial[1])}

    def record():
        work["retained_frontier_counts_backward"].append(len(current))
        work["max_frontier_states_actual"] = max(work["max_frontier_states_actual"], len(current))
        l1 = sum(map(abs, current.values()), Fraction(0))
        squared = sum((v * v for v in current.values()), Fraction(0))
        assert squared <= 1
        work["coefficient_l1_backward"].append(l1)
        work["coefficient_squared_mass_backward"].append(squared)

    record()
    for j in range(len(compiled.triples), 0, -1):
        following = {}
        for key, coefficient in current.items():
            physical = spaces[j].lift(key, input_bits)
            for weight, pauli in _ccz_pullback(compiled.triples[j - 1], physical):
                work["candidate_transitions_inspected"] += 1
                restricted = spaces[j - 1].project(pauli, input_bits)
                if restricted is None:
                    continue
                new_key, sign = restricted
                following[new_key] = following.get(new_key, Fraction(0)) + coefficient * weight * sign
        current = {key: value for key, value in following.items() if value}
        assert len(current) <= profiles[j - 1]["state_bound"]
        record()
    assert set(current) <= {(0, 0)}
    assert work["candidate_transitions_inspected"] <= work["candidate_transitions_planned"]
    value = current.get((0, 0), Fraction(0))
    return {"status": "exact", "value": value, "reason": "reachable_code_pauli_quotient",
            "profiles": profiles, "work": work, "circuit_compiler": metadata}
