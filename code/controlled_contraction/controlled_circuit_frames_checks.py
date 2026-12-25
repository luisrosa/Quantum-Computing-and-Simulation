#!/usr/bin/env python3
"""Independent bounded checks for circuit-derived finite Gaussian frames."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import random

from controlled_circuit_frames import (
    PermutationFrame, CircuitMacro, gaussian_from_table, evaluate_circuit_frames,
    default_catalogue, _macro_table,
)
from controlled_residual_checks import independent_statevector


def _sign(poly, x):
    return 1 - 2 * (sum(x & monomial == monomial for monomial in poly) & 1)


def _exhaustive_gaussian_tables(n):
    """Generate the Gaussian class independently by every support and quadratic."""
    count = 1 << n
    monomials = [0] + [1 << i for i in range(n)]
    monomials += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    result = {(0,) * count}
    for mask in range(1, 1 << count):
        support = tuple(x for x in range(count) if mask >> x & 1)
        origin = support[0]
        differences = {x ^ origin for x in support}
        if any(a ^ b not in differences for a in differences for b in differences):
            continue
        for coefficients in range(1 << len(monomials)):
            phase = tuple(m for i, m in enumerate(monomials) if coefficients >> i & 1)
            result.add(tuple(_sign(phase, x) if x in support else 0 for x in range(count)))
    return result


def toffoli(a, b, c):
    return [("H", c), ("CCZ", a, b, c), ("H", c)]


def connected_macro_family(blocks):
    """T H_ab, cyclic CZ(a_j,b_{j+1}), then T H_ab T on every block."""
    if blocks < 2:
        raise ValueError("the connected diagnostic uses at least two registers")
    gates = []
    for j in range(blocks):
        a, b, c = 3 * j, 3 * j + 1, 3 * j + 2
        gates += [("H", a), ("H", b)] + toffoli(a, b, c)
    for j in range(blocks):
        gates.append(("CZ", 3 * j, 3 * ((j + 1) % blocks) + 1))
    for j in range(blocks):
        a, b, c = 3 * j, 3 * j + 1, 3 * j + 2
        gates += toffoli(a, b, c) + [("H", a), ("H", b)] + toffoli(a, b, c)
    return tuple(gates)


def run_checks():
    if not __debug__:
        raise RuntimeError("run checks with assertions enabled")
    exhaustive, accepted = 0, 0
    for n in range(4):
        reference = _exhaustive_gaussian_tables(n)
        for values in product((-1, 0, 1), repeat=1 << n):
            kernel = gaussian_from_table(values)
            assert (kernel is not None) == (values in reference), (n, values)
            if kernel is not None:
                assert tuple(kernel.value(x) for x in range(1 << n)) == values
                accepted += 1
            exhaustive += 1
    rng = random.Random(19481209)
    rational_cases = 80
    for _ in range(rational_cases):
        n = rng.randrange(1, 6)
        possible = [0] + [1 << i for i in range(n)]
        possible += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        phase = tuple(m for m in possible if rng.randrange(2))
        tests = [(rng.randrange(1 << n), rng.randrange(2))
                 for _ in range(rng.randrange(n + 1))]
        coefficient = Fraction(rng.choice((-7, -3, 2, 5)), rng.choice((3, 5, 11)))
        values = tuple(coefficient * _sign(phase, x)
                       if all((x & row).bit_count() % 2 == rhs for row, rhs in tests) else 0
                       for x in range(1 << n))
        kernel = gaussian_from_table(values)
        assert kernel is not None
        assert tuple(kernel.value(x) for x in range(1 << n)) == values
    assert gaussian_from_table((1, 2)) is None
    assert gaussian_from_table((1, 1, 1, 0)) is None
    assert gaussian_from_table(tuple(1 - 2 * int(x == 7) for x in range(8))) is None

    random_clifford = 48
    for _ in range(random_clifford):
        n = rng.randrange(1, 5)
        gates = []
        for _ in range(rng.randrange(1, 11)):
            kind = rng.choice(("H", "Z", "CZ") if n >= 2 else ("H", "Z"))
            arity = 2 if kind == "CZ" else 1
            gates.append((kind, *rng.sample(range(n), arity)))
        parity, basis = rng.randrange(1 << n), rng.randrange(1 << n)
        answer = evaluate_circuit_frames(n, gates, parity, basis)
        assert answer["status"] == "exact"
        assert answer["value"] == independent_statevector(n, gates, parity, basis)

    # A one-register macro has four default input/output frame choices. Check
    # feasibility exhaustively, independently of the bag-message constructor.
    random_macro = 40
    macro_successes = 0
    frames = default_catalogue(3)
    inverses = tuple(frame.inverse_table() for frame in frames)
    for _ in range(random_macro):
        gates = []
        for _ in range(rng.randrange(2, 13)):
            kind = rng.choice(("H", "Z", "CZ", "CCZ"))
            arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}[kind]
            gates.append((kind, *rng.sample(range(3), arity)))
        parity, basis = rng.randrange(8), rng.randrange(8)
        physical = _macro_table(CircuitMacro((0,), tuple(gates)), ((0, 1, 2),))
        feasible = False
        for left, right in product(range(2), repeat=2):
            framed = tuple(physical[inverses[left][u] | (inverses[right][v] << 3)]
                           for v in range(8) for u in range(8))
            readout = tuple(1 - 2 * ((parity & inverses[right][u]).bit_count() & 1)
                            for u in range(8))
            feasible |= (gaussian_from_table(framed) is not None
                         and gaussian_from_table(readout) is not None)
        answer = evaluate_circuit_frames(3, gates, parity, basis)
        assert (answer["status"] == "exact") == feasible
        if feasible:
            macro_successes += 1
            assert answer["value"] == independent_statevector(3, gates, parity, basis)
        else:
            assert answer["status"] == "no_local_certificate" and answer["value"] is None

    # A failure of this representation is not a failure to determine an easy scalar.
    isolated = evaluate_circuit_frames(3, [("CCZ", 0, 1, 2)], 1)
    assert isolated["status"] == "no_local_certificate" and isolated["value"] is None
    assert isolated["reason"] == "isolated_ccz_bias_obstruction"
    assert independent_statevector(3, [("CCZ", 0, 1, 2)], 1) == 1
    grouped = evaluate_circuit_frames(3, toffoli(0, 1, 2), 4)
    assert grouped["status"] == "exact" and grouped["value"] == 1
    assert grouped["assembled_scalar"] == 1  # unnormalized H factors cancel exactly

    # The only supplied 5-bit frame has a cubic inverse last-bit readout.
    def triangular(x):
        a, b, c, d, e = tuple((x >> i) & 1 for i in range(5))
        return a | b << 1 | c << 2 | (d ^ a * b) << 3 | (e ^ c * d) << 4
    frame = PermutationFrame(tuple(triangular(x) for x in range(32)), "triangular")
    bad_readout = evaluate_circuit_frames(5, [], 16, register_size=5, catalogues=((frame,),))
    assert bad_readout["status"] == "no_local_certificate"
    good_readout = evaluate_circuit_frames(5, [], 1, register_size=5, catalogues=((frame,),))
    assert good_readout["status"] == "exact" and good_readout["value"] == 1

    zero = evaluate_circuit_frames(0, [], 0)
    assert zero["status"] == "exact" and zero["value"] == 1
    signed = evaluate_circuit_frames(1, [("H", 0), ("H", 0)], 1, 1)
    assert signed["value"] == -1 and signed["assembled_scalar"] == 1
    cap_cases = 0
    for caps in ({"max_assignments": 0}, {"max_local_work": 0}, {"max_table_entries": 1}):
        result = evaluate_circuit_frames(3, toffoli(0, 1, 2), 4, **caps)
        assert result["status"] == "unresolved" and result["value"] is None
        if "work" in result:
            assert result["work"]["local_tuples_checked"] == 0
            assert result["work"]["bag_assignments_checked"] == 0
        cap_cases += 1
    invalid_cases = [
        lambda: gaussian_from_table((1, 1, 1)),
        lambda: gaussian_from_table((1.0, -1.0)),
        lambda: PermutationFrame((0, 0)).validate(),
        lambda: evaluate_circuit_frames(2, [("CZ", 0, 0)], 1),
        lambda: evaluate_circuit_frames(2, [(["H"], 0)], 1),
        lambda: evaluate_circuit_frames(2, [("H", 2)], 1),
        lambda: evaluate_circuit_frames(2, [], 4),
        lambda: evaluate_circuit_frames(2, [], 1, register_size=0),
        lambda: evaluate_circuit_frames(2, [], 1, max_macro_registers=0),
        lambda: evaluate_circuit_frames(2, [], 1, catalogues=((),)),
    ]
    for operation in invalid_cases:
        try:
            operation()
        except ValueError:
            pass
        else:
            raise AssertionError("invalid input accepted")
    scalable = []
    for blocks in (3, 20):
        gates = connected_macro_family(blocks)
        answer = evaluate_circuit_frames(3 * blocks, gates, 4)
        assert answer["status"] == "exact" and answer["value"] == Fraction(1, 2)
        assert answer["work"]["literal_ccz"] == 3 * blocks
        assert answer["work"]["max_macro_registers_used"] == 2
        assert answer["work"]["decomposition_width"] == 3
        assert answer["assembled_scalar"] == Fraction(1, 1 << (4 * blocks))
        if blocks == 3:
            assert independent_statevector(9, gates, 4) == answer["value"]
        scalable.append({
            "physical_wires": 3 * blocks, "registers": blocks,
            "literal_gates": len(gates), "value": str(answer["value"]),
            "assembled_scalar": str(answer["assembled_scalar"]),
            "independent_statevector_checked": blocks == 3,
            **answer["work"],
        })
    return {
        "all_checks_passed": True,
        "exhaustive_signed_tables_through_three_bits": exhaustive,
        "exhaustive_gaussian_tables_accepted": accepted,
        "random_rational_gaussian_tables": rational_cases,
        "random_clifford_circuits": random_clifford,
        "random_macro_feasibility_comparisons": random_macro,
        "random_macro_exact_successes": macro_successes,
        "isolated_ccz_no_go_and_grouped_toffoli_checked": True,
        "endpoint_readout_rejection_checked": True,
        "zero_register_and_normalization_sign_checked": True,
        "pre_expansion_caps_checked": cap_cases, "invalid_inputs_rejected": len(invalid_cases),
        "connected_macro_families": scalable,
        "source_sha256": hashlib.sha256(Path(__file__).with_name(
            "controlled_circuit_frames.py").read_bytes()).hexdigest(),
        "scope": "Complete finite frame search for the deterministically compiled macros and catalogues; no universal circuit simulation claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = run_checks()
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded)
