#!/usr/bin/env python3
"""Independent bounded checks of literal-circuit reachable-code Pauli quotients."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random

from controlled_cubic import circuit_expectation_direct
from controlled_pauli_quotient import (
    SignedPauli, _BinarySpace, _ccz_pullback, compile_literal,
    evaluate_circuit, frontier_profile,
)


def _action(pauli: SignedPauli, basis: int):
    return basis ^ pauli.u, (1j ** pauli.eta) * (-1) ** ((pauli.z & basis).bit_count() & 1)


def _cnot(control: int, target: int):
    return [("H", target), ("CZ", control, target), ("H", target)]


def ghz_family(m: int):
    prepare = [("H", 0)]
    for wire in range(1, 2 * m + 1):
        prepare.extend(_cnot(0, wire))
    diagonal = [("CCZ", 0, 2 * i + 1, 2 * i + 2) for i in range(m)]
    return 2 * m + 1, prepare + diagonal + list(reversed(prepare)), 1


def palindrome_family(m: int):
    word = []
    for i in range(m):
        wires = (3 * i, 3 * i + 1, 3 * i + 2)
        local_h = [("H", j) for j in wires]
        word += local_h + [("CCZ", *wires)] + list(reversed(local_h))
    return 3 * m, word + list(reversed(word)), sum(1 << (3 * i) for i in range(m))


def _must_reject(operation):
    try:
        operation()
    except ValueError:
        return 1
    raise AssertionError("invalid input was not rejected")


def run_checks():
    rng = random.Random(20261208)
    local_elements = 0
    for signs in range(8):
        axes = tuple(SignedPauli(0, 1 << i, 2 * ((signs >> i) & 1)) for i in range(3))
        for u in range(8):
            for z in range(8):
                pauli = SignedPauli(u, z, (u & z).bit_count() % 4)
                terms = _ccz_pullback(axes, pauli)
                for basis in range(8):
                    final, amplitude = _action(pauli, basis)
                    expected = amplitude * (-1) ** (
                        int((basis ^ signs) == 7) ^ int((final ^ signs) == 7))
                    actual = 0
                    for weight, candidate in terms:
                        destination, value = _action(candidate, basis)
                        assert destination == final
                        actual += weight * value
                    assert actual == expected
                    local_elements += 1

    compressions = 0
    for n in range(1, 7):
        for _ in range(30):
            code = _BinarySpace(n, [rng.randrange(1 << n) for _ in range(rng.randrange(n + 1))])
            inputs = [0]
            for vector in code.basis:
                inputs += [v ^ vector for v in inputs]
            x = rng.randrange(1 << n)
            u, z = rng.randrange(1 << n), rng.randrange(1 << n)
            pauli = SignedPauli(u, z, ((u & z).bit_count() + 2 * rng.randrange(2)) % 4)
            restricted = code.project(pauli, x)
            if restricted is None:
                assert all((v ^ u) not in inputs for v in inputs)
            else:
                (alpha, beta), sign = restricted
                logical = SignedPauli(alpha, beta, (alpha & beta).bit_count() % 4)
                assert code.project(code.lift((alpha, beta), x), x) == ((alpha, beta), 1)
                for t, physical in enumerate(inputs):
                    destination, expected = _action(pauli, x ^ physical)
                    logical_destination, actual = _action(logical, t)
                    assert destination == x ^ inputs[logical_destination]
                    assert expected == sign * actual
            compressions += 1

    cat_code = _BinarySpace(2, (3,))
    assert cat_code.project(SignedPauli(3, 0, 0), 0) == ((1, 0), 1)
    assert cat_code.project(SignedPauli(3, 3, 2), 0) == ((1, 0), -1)
    assert cat_code.project(SignedPauli(3, 3, 2), 1) == ((1, 0), 1)

    random_cases = 0
    max_actual = 0
    for _ in range(160):
        n = rng.randrange(1, 6)
        gates = []
        kinds = ["H", "Z"] + (["CZ"] if n >= 2 else []) + (["CCZ"] if n >= 3 else [])
        for _ in range(rng.randrange(25)):
            kind = rng.choice(kinds)
            arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}[kind]
            gates.append((kind, *rng.sample(range(n), arity)))
        x, target = rng.randrange(1 << n), rng.randrange(1 << n)
        result = evaluate_circuit(n, gates, target, input_bits=x,
                                  max_frontier_states=1 << (2 * n),
                                  max_transitions=1000000)
        assert result["status"] == "exact"
        assert result["value"] == circuit_expectation_direct(n, gates, target, x)
        m = sum(g[0] == "CCZ" for g in gates)
        assert (1 << m) % result["value"].denominator == 0
        assert not result["work"]["global_assignment_loop"]
        max_actual = max(max_actual, result["work"]["max_frontier_states_actual"])
        random_cases += 1

    small_cat = []
    for m in range(5):
        n, gates, target = ghz_family(m)
        result = evaluate_circuit(n, gates, target)
        assert result["status"] == "exact" and result["value"] == (-1) ** m
        assert result["value"] == circuit_expectation_direct(n, gates, target)
        assert result["work"]["max_quotient_width"] == 0
        assert result["work"]["max_frontier_states_actual"] == 1
        small_cat.append(m)

    n, gates, target = ghz_family(64)
    large = evaluate_circuit(n, gates, target, max_frontier_states=1, max_transitions=256)
    assert large["status"] == "exact" and large["value"] == 1
    assert large["work"]["max_quotient_width"] == 0
    assert large["work"]["max_unquotiented_corridor_width"] == 128
    assert large["work"]["candidate_transitions_inspected"] == 256
    assert large["work"]["max_frontier_states_actual"] == 1
    assert all(v == 1 for v in large["work"]["coefficient_squared_mass_backward"])

    pn, pgates, ptarget = palindrome_family(3)
    palindrome = evaluate_circuit(pn, pgates, ptarget)
    assert palindrome["status"] == "exact" and palindrome["value"] == 1
    assert palindrome["value"] == circuit_expectation_direct(pn, pgates, ptarget)
    assert palindrome["work"]["max_quotient_width"] == 6
    assert palindrome["work"]["max_frontier_states_actual"] == 64
    capped = evaluate_circuit(pn, pgates, ptarget, max_frontier_states=2)
    assert capped["status"] == "unresolved" and capped["value"] is None
    assert capped["work"]["candidate_transitions_inspected"] == 0
    transition_cap = evaluate_circuit(n, gates, target, max_transitions=0)
    assert transition_cap["status"] == "unresolved"
    assert transition_cap["work"]["candidate_transitions_inspected"] == 0
    zero = evaluate_circuit(1, [("H", 0)], 1, max_frontier_states=0, max_transitions=0)
    assert zero["status"] == "exact" and zero["value"] == 0
    assert evaluate_circuit(0, [], 0)["value"] == 1
    p = frontier_profile(pn, pgates, ptarget)
    assert p["max_quotient_width"] == 6

    rejected = sum(_must_reject(operation) for operation in (
        lambda: compile_literal(-1, [], 0),
        lambda: compile_literal(2, [], 4),
        lambda: compile_literal(2, [], 0, input_bits=4),
        lambda: compile_literal(3, [("CCZ", 0, 0, 1)], 1),
        lambda: compile_literal(3, [("T", 0)], 1),
        lambda: compile_literal(3, [("CZ", -1, 1)], 1),
        lambda: compile_literal(3, [("H", 3)], 1),
        lambda: evaluate_circuit(1, [], 0, max_transitions=-1),
        lambda: SignedPauli(1, 1, 0).validate(1),
        lambda: SignedPauli(0, 0, 2.0).validate(1),
    ))
    source = Path(__file__).with_name("controlled_pauli_quotient.py")
    return {
        "all_checks_passed": True,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "signed_CCZ_local_matrix_elements": local_elements,
        "random_code_projection_and_lift_cases": compressions,
        "phase_sensitive_XX_YY_code_regression": True,
        "random_literal_circuits_vs_independent_exact_statevector": random_cases,
        "max_random_dictionary_size": max_actual,
        "bounded_GHZ_family_parameters": small_cat,
        "scalable_GHZ_family": {
            "wires": n, "CCZ_gates": 64, "literal_gates": len(gates), "value": str(large["value"]),
            "max_quotient_width": 0, "max_unquotiented_corridor_width": 128,
            "max_dictionary_size": 1, "local_transitions": 256,
            "basis_or_statevector_enumeration": False,
        },
        "literal_identity_high_width_regression": {
            "wires": pn, "CCZ_gates": 6, "value": str(palindrome["value"]),
            "max_quotient_width": 6, "max_dictionary_size": 64,
            "scope": "A fixed-presentation width obstruction; the palindrome has an easy cancellation rewrite.",
        },
        "pre_expansion_cap_rejections": 2,
        "early_zero_with_zero_budget": True,
        "invalid_inputs_rejected": rejected,
        "scope": "Exact rational selected Z parity on explicit H,Z,CZ,CCZ circuits; no universal width claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_checks()
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
