#!/usr/bin/env python3
"""Construct and evaluate a finite Gaussian-frame problem from a literal circuit.

Input gates are H, Z, CZ, CCZ. Registers, consecutive macros, a default finite
frame catalogue, and a min-fill tree decomposition are constructed explicitly.
Local truth tables are charged and capped; no global statevector is constructed.
Completeness is relative to those macros and catalogues. A failed frame search
is neither a zero expectation nor a hardness certificate.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

from controlled_cubic import Affine, add, bits, substitute
from controlled_layered import affine_solution
from controlled_frame_search import TreeDecomposition, _validate_tree
from controlled_gaussian_kernels import BoundaryKernel, GaussianChart, normalize_kernel


@dataclass(frozen=True)
class PermutationFrame:
    """An explicit bijection: images[x] is the image coordinate of physical x."""
    images: tuple[int, ...]
    name: str = "explicit"

    def validate(self) -> int:
        size = len(self.images)
        if size == 0 or size & (size - 1) or any(type(v) is not int for v in self.images):
            raise ValueError("a frame needs a power-of-two permutation table")
        if sorted(self.images) != list(range(size)):
            raise ValueError("frame table is not a permutation")
        return size.bit_length() - 1

    def inverse_table(self) -> tuple[int, ...]:
        self.validate()
        result = [0] * len(self.images)
        for x, image in enumerate(self.images):
            result[image] = x
        return tuple(result)


@dataclass(frozen=True)
class CircuitMacro:
    registers: tuple[int, ...]
    gates: tuple[tuple, ...]


@dataclass(frozen=True)
class _Factor:
    ports: tuple[int, ...]
    kind: str
    index: int

    @property
    def scope(self) -> tuple[int, ...]:
        return tuple(sorted(self.ports))


def default_catalogue(size: int) -> tuple[PermutationFrame, ...]:
    """Identity and one Toffoli frame; identity alone below three bits."""
    identity = tuple(range(1 << size))
    answer = [PermutationFrame(identity, "identity")]
    if size >= 3:
        target = 1 << (size - 1)
        answer.append(PermutationFrame(
            tuple(x ^ (target if x & 3 == 3 else 0) for x in identity), "toffoli"))
    return tuple(answer)


def _parity(mask: int, value: int) -> int:
    return (mask & value).bit_count() & 1


def _combine(columns: tuple[int, ...], label: int) -> int:
    result = 0
    for i in bits(label):
        result ^= columns[i]
    return result


def gaussian_from_table(values: tuple[int | Fraction, ...]) -> BoundaryKernel | None:
    """Complete recognition of a rational signed Gaussian function in table size.

    Zero support is accepted as the zero kernel. Otherwise support must be
    affine, all nonzero magnitudes equal, and the sign quadratic on the support.
    The phase extension away from the support is explicitly reconstructed.
    """
    length = len(values)
    if length == 0 or length & (length - 1):
        raise ValueError("kernel table length must be a positive power of two")
    if any(not isinstance(value, (int, Fraction)) for value in values):
        raise ValueError("kernel table entries must be exact rationals")
    n = length.bit_length() - 1
    occupied = tuple(i for i, value in enumerate(values) if value)
    if not occupied:
        return BoundaryKernel(n, kappa=Fraction(0))
    origin = occupied[0]
    magnitude = abs(values[origin])
    if any(abs(values[i]) != magnitude for i in occupied):
        return None
    # The annihilator of all point differences describes their affine hull.
    perpendicular = affine_solution(
        tuple(Affine(i ^ origin) for i in occupied), n)
    if perpendicular is None:
        raise ArithmeticError("a homogeneous annihilator was inconsistent")
    equations = tuple(Affine(row, _parity(row, origin)) for row in perpendicular[1])
    parametrization = affine_solution(equations, n)
    if parametrization is None:
        raise ArithmeticError("an affine hull was inconsistent")
    offset, columns, rank = parametrization
    dimension = len(columns)
    if len(occupied) != 1 << dimension:
        return None
    scalar = Fraction(values[offset])
    coefficients = [
        int(Fraction(values[offset ^ _combine(columns, v)]) != scalar)
        for v in range(1 << dimension)
    ]
    for i in range(dimension):
        for mask in range(1 << dimension):
            if mask >> i & 1:
                coefficients[mask] ^= coefficients[mask ^ (1 << i)]
    phase = frozenset(mask for mask, coefficient in enumerate(coefficients) if coefficient)
    if any(mask.bit_count() > 2 for mask in phase):
        return None
    # Find linear coordinates dual to the injective support columns.
    coordinates = []
    for j in range(dimension):
        dual = affine_solution(
            tuple(Affine(column, int(i == j)) for i, column in enumerate(columns)), n)
        if dual is None:
            raise ArithmeticError("independent support columns had no dual")
        linear = dual[0]
        coordinates.append(Affine(linear, _parity(linear, offset)))
    return BoundaryKernel(n, substitute(phase, coordinates), equations, scalar)


def _validate_circuit(n: int, gates: tuple[tuple, ...], parity: int, input_bits: int) -> None:
    if type(n) is not int or n < 0:
        raise ValueError("invalid wire count")
    if any(type(value) is not int or value < 0 or value.bit_length() > n
           for value in (parity, input_bits)):
        raise ValueError("invalid input or output parity")
    arities = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    for gate in gates:
        if (not isinstance(gate, tuple) or not gate or type(gate[0]) is not str or gate[0] not in arities
                or len(gate) != arities[gate[0]] + 1
                or any(type(i) is not int or i < 0 or i >= n for i in gate[1:])
                or len(set(gate[1:])) != len(gate) - 1):
            raise ValueError("invalid literal gate")


def consecutive_macros(gates: tuple[tuple, ...], register_of: tuple[int, ...],
                       max_registers: int) -> tuple[CircuitMacro, ...]:
    """Greedy consecutive grouping; an oversized primitive remains one factor."""
    if type(max_registers) is not int or max_registers < 1:
        raise ValueError("macro register limit must be positive")
    macros, pending = [], []
    used = set()
    for gate in gates:
        touched = {register_of[i] for i in gate[1:]}
        if pending and len(used | touched) > max_registers:
            macros.append(CircuitMacro(tuple(sorted(used)), tuple(pending)))
            pending, used = [], set()
        if len(touched) > max_registers:
            macros.append(CircuitMacro(tuple(sorted(touched)), (gate,)))
        else:
            pending.append(gate)
            used |= touched
    if pending:
        macros.append(CircuitMacro(tuple(sorted(used)), tuple(pending)))
    return tuple(macros)


def min_fill_decomposition(count: int, scopes: tuple[tuple[int, ...], ...]) -> TreeDecomposition:
    """Construct a valid decomposition; makes no minimum-width claim."""
    if count == 0:
        return TreeDecomposition(((),), ())
    adjacency = [set() for _ in range(count)]
    for scope in scopes:
        for a, b in combinations(scope, 2):
            adjacency[a].add(b)
            adjacency[b].add(a)
    alive = set(range(count))
    order, bags, later = [], [], []
    while alive:
        def score(v):
            neighbors = sorted(adjacency[v] & alive)
            missing = sum(b not in adjacency[a] for a, b in combinations(neighbors, 2))
            return missing, len(neighbors), v
        vertex = min(alive, key=score)
        neighbors = adjacency[vertex] & alive
        order.append(vertex)
        bags.append(tuple(sorted({vertex} | neighbors)))
        later.append(tuple(neighbors))
        for a, b in combinations(neighbors, 2):
            adjacency[a].add(b)
            adjacency[b].add(a)
        alive.remove(vertex)
    position = {vertex: i for i, vertex in enumerate(order)}
    edges, roots = [], []
    for i, neighbors in enumerate(later):
        if neighbors:
            edges.append((i, min(position[v] for v in neighbors)))
        else:
            roots.append(i)
    edges.extend((roots[i], roots[i + 1]) for i in range(len(roots) - 1))
    return TreeDecomposition(tuple(bags), tuple(edges))


def _macro_table(macro: CircuitMacro, registers: tuple[tuple[int, ...], ...]) -> tuple[int, ...]:
    """Integer kernel with every Hadamard replaced by its unnormalized matrix."""
    wires = tuple(wire for block in macro.registers for wire in registers[block])
    positions = {wire: i for i, wire in enumerate(wires)}
    dimension = 1 << len(wires)
    table = [0] * (dimension * dimension)
    for source in range(dimension):
        state = [0] * dimension
        state[source] = 1
        for gate in macro.gates:
            indices = tuple(positions[wire] for wire in gate[1:])
            if gate[0] == "H":
                flag = 1 << indices[0]
                for x in range(dimension):
                    if not x & flag:
                        a, b = state[x], state[x | flag]
                        state[x], state[x | flag] = a + b, a - b
            else:
                mask = sum(1 << i for i in indices)
                for x in range(dimension):
                    if x & mask == mask:
                        state[x] = -state[x]
        for target, value in enumerate(state):
            table[source | (target << len(wires))] = value
    return tuple(table)


def _reindex(values, factor, choices, domains, widths):
    inverses = [domains[port][choices[port]].inverse_table() for port in factor.ports]
    result = []
    for label in range(len(values)):
        physical, shift = 0, 0
        for port, inverse in zip(factor.ports, inverses):
            physical |= inverse[(label >> shift) & ((1 << widths[port]) - 1)] << shift
            shift += widths[port]
        result.append(values[physical])
    return tuple(result)


def _lift_phase(phase, coordinates):
    return frozenset(sum(1 << coordinates[i] for i in bits(mask)) for mask in phase)


def _lift_equation(equation, coordinates):
    return Affine(sum(1 << coordinates[i] for i in bits(equation.mask)), equation.const)


def evaluate_circuit_frames(n: int, gates, parity: int, input_bits: int = 0, *,
                            register_size: int = 3, max_macro_registers: int = 1,
                            catalogues=None, max_assignments: int = 100000,
                            max_table_entries: int = 1 << 16,
                            max_local_work: int = 10000000) -> dict:
    """Compile, identify, and exactly evaluate a finite framed-macro regime.

    All catalogues, local factors, and a tree decomposition are constructed if
    not supplied. Catalogues are per physical register. The same selected frame
    is used in both copies of the real expectation. Caps cover every scheduled
    candidate table entry and bag assignment before exponential construction.
    Polynomial compilation and elimination overhead is charged separately.
    """
    gates = tuple(tuple(gate) for gate in gates)
    _validate_circuit(n, gates, parity, input_bits)
    if type(register_size) is not int or register_size < 1:
        raise ValueError("register size must be positive")
    for bound in (max_assignments, max_table_entries, max_local_work):
        if type(bound) is not int or bound < 0:
            raise ValueError("work caps must be nonnegative integers")
    if type(max_macro_registers) is not int or max_macro_registers < 1:
        raise ValueError("macro register limit must be positive")
    registers = tuple(tuple(range(i, min(n, i + register_size)))
                      for i in range(0, n, register_size))
    if any(1 << len(register) > max_table_entries for register in registers):
        return {"status": "unresolved", "value": None, "reason": "frame_table_cap"}
    if catalogues is None:
        catalogues = tuple(default_catalogue(len(register)) for register in registers)
    else:
        catalogues = tuple(tuple(catalogue) for catalogue in catalogues)
        if len(catalogues) != len(registers):
            raise ValueError("one catalogue is required per register")
    for register, catalogue in zip(registers, catalogues):
        if not catalogue:
            raise ValueError("catalogues cannot be empty")
        for frame in catalogue:
            if not isinstance(frame, PermutationFrame) or frame.validate() != len(register):
                raise ValueError("frame dimension does not match its register")
    register_of = tuple(i // register_size for i in range(n))
    macros = consecutive_macros(gates, register_of, max_macro_registers)
    domains = list(catalogues)
    widths = [len(register) for register in registers]
    live = list(range(len(registers)))
    factors = []
    for j, macro in enumerate(macros):
        incoming = tuple(live[block] for block in macro.registers)
        outgoing = []
        for block in macro.registers:
            live[block] = len(domains)
            outgoing.append(live[block])
            domains.append(catalogues[block])
            widths.append(len(registers[block]))
        factors.append(_Factor(incoming + tuple(outgoing), "macro", j))
    for block, port in enumerate(live):
        factors.append(_Factor((port,), "readout", block))
    tree = min_fill_decomposition(len(domains), tuple(f.scope for f in factors))
    parent, order, owners = _validate_tree(tree, len(domains), tuple(factors))
    sizes = [1 << sum(widths[port] for port in f.ports) for f in factors]
    planned_tuples = sum(prod(len(domains[port]) for port in f.scope) for f in factors)
    planned_entries = sum(size * prod(len(domains[port]) for port in f.scope)
                          for size, f in zip(sizes, factors))
    planned_bags = sum(prod(len(domains[port]) for port in bag) for bag in tree.bags)
    work = {
        "macro_count": len(macros), "register_count": len(registers),
        "max_macro_registers_used": max((len(m.registers) for m in macros), default=0),
        "frame_variables": len(domains), "decomposition_width": max(map(len, tree.bags)) - 1,
        "global_frame_assignment_product": prod(map(len, domains)),
        "planned_local_tuples": planned_tuples, "planned_local_entries": planned_entries,
        "planned_bag_assignments": planned_bags,
        "local_tuples_checked": 0, "local_entries_checked": 0, "bag_assignments_checked": 0,
        "gaussian_normalizations": 0,
        "global_assignment_enumeration": False,
        "hadamards": sum(gate[0] == "H" for gate in gates),
        "literal_ccz": sum(gate[0] == "CCZ" for gate in gates),
    }
    for j, macro in enumerate(macros):
        if len(macro.gates) == 1 and macro.gates[0][0] == "CCZ":
            return {"status": "no_local_certificate", "value": None,
                    "reason": "isolated_ccz_bias_obstruction", "macro": j, "work": work}
    if (any(size > max_table_entries for size in sizes)
            or planned_tuples + planned_bags > max_assignments
            or planned_entries > max_local_work):
        return {"status": "unresolved", "value": None, "reason": "planned_work_cap", "work": work}
    tables = []
    for factor in factors:
        if factor.kind == "macro":
            physical = _macro_table(macros[factor.index], registers)
        else:
            wires = registers[factor.index]
            mask = sum(((parity >> wire) & 1) << j for j, wire in enumerate(wires))
            physical = tuple(1 - 2 * _parity(mask, x) for x in range(1 << len(wires)))
        allowed = {}
        for values in product(*(range(len(domains[port])) for port in factor.scope)):
            assignment = dict(zip(factor.scope, values))
            framed = _reindex(physical, factor, assignment, domains, widths)
            kernel = gaussian_from_table(framed)
            work["local_tuples_checked"] += 1
            work["local_entries_checked"] += len(framed)
            if kernel is not None:
                allowed[values] = kernel
        tables.append(allowed)
    children = [[] for _ in tree.bags]
    factors_at = [[] for _ in tree.bags]
    for factor_id, owner in enumerate(owners):
        factors_at[owner].append(factor_id)
    for child, par in enumerate(parent):
        if par >= 0:
            children[par].append(child)
    separators = [tuple(sorted(set(tree.bags[i]) & set(tree.bags[parent[i]])))
                  if parent[i] >= 0 else () for i in range(len(tree.bags))]
    messages = [{} for _ in tree.bags]
    for node in reversed(order):
        bag = tree.bags[node]
        for values in product(*(range(len(domains[port])) for port in bag)):
            work["bag_assignments_checked"] += 1
            assignment = dict(zip(bag, values))
            if any(tuple(assignment[port] for port in factors[f].scope) not in tables[f]
                   for f in factors_at[node]):
                continue
            if any(tuple(assignment[port] for port in separators[child]) not in messages[child]
                   for child in children[node]):
                continue
            key = tuple(assignment[port] for port in separators[node])
            messages[node].setdefault(key, values)
    if () not in messages[0]:
        return {"status": "no_local_certificate", "value": None,
                "reason": "no_assignment_in_compiled_macro_format", "work": work}
    choices = [-1] * len(domains)
    queue = [(0, ())]
    for node, key in queue:
        assignment = dict(zip(tree.bags[node], messages[node][key]))
        for port, choice in assignment.items():
            if choices[port] not in (-1, choice):
                raise ArithmeticError("inconsistent reconstructed frame")
            choices[port] = choice
        for child in children[node]:
            queue.append((child, tuple(assignment[port] for port in separators[child])))
    if any(choice < 0 for choice in choices):
        raise ArithmeticError("a frame variable was omitted")
    offsets, count = [], 0
    for width in widths:
        offsets.append(count)
        count += width
    phase, equations = frozenset(), []
    scalar = Fraction(1, 1 << work["hadamards"])
    for factor, table in zip(factors, tables):
        kernel = table[tuple(choices[port] for port in factor.scope)]
        copies = (0, 1) if factor.kind == "macro" else (0,)
        for copy in copies:
            coordinates = tuple(copy * count + offsets[port] + j
                                for port in factor.ports for j in range(widths[port]))
            phase = add(phase, _lift_phase(kernel.phase, coordinates))
            equations.extend(_lift_equation(eq, coordinates) for eq in kernel.support)
            scalar *= kernel.kappa
    for block, wires in enumerate(registers):
        physical = sum(((input_bits >> wire) & 1) << j for j, wire in enumerate(wires))
        framed = domains[block][choices[block]].images[physical]
        for copy in (0, 1):
            equations.extend(Affine(1 << (copy * count + offsets[block] + j),
                                    (framed >> j) & 1) for j in range(widths[block]))
        port = live[block]
        equations.extend(Affine((1 << (offsets[port] + j)) |
                                (1 << (count + offsets[port] + j)))
                         for j in range(widths[port]))
    kernel, witness = normalize_kernel(GaussianChart(
        internal_bits=2 * count, boundary_bits=0, phase=phase,
        equations=tuple(equations), kappa=scalar))
    work["gaussian_normalizations"] = 1
    return {
        "status": "exact", "value": kernel.value(0),
        "reason": "verified_circuit_macro_frames", "work": work,
        "frame_choices": tuple(choices), "tree_decomposition": tree,
        "macros": macros, "gaussian_witness": witness,
        "assembled_scalar": scalar, "summed_bits": 2 * count,
        "source_gate_count": len(gates), "selected_parity": parity,
    }
