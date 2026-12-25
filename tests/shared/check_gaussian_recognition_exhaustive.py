#!/usr/bin/env python3
"""Bounded independent check of exact one-Gaussian recognition.

This script checks the theorem's support-hull/phase-recovery algorithm using
an exact dense mass oracle on THREE Boolean variables. It does not import or
exercise the production Gaussian-sum implementation. The independent oracle
uses direct affine-support construction and a full Boolean Mobius transform.
Full tables occur only in this finite verification script, never in the
production algorithm or the polynomial-work theorem.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path


def independent_binary_basis(vectors):
    pivots = {}
    for original in vectors:
        row = original
        for pivot in sorted(pivots, reverse=True):
            if (row >> pivot) & 1:
                row ^= pivots[pivot]
        if row:
            pivots[row.bit_length() - 1] = row
    return tuple(pivots.values())


def affine_addresses(origin, columns):
    addresses = [origin]
    for column in columns:
        addresses += [point ^ column for point in addresses]
    return addresses


def recognize_with_dense_affine_mass(values, n):
    """Implement support-hull discovery and candidate residual exactly."""
    total_mass = sum(value * value for value in values)
    if not total_mass:
        return True

    def mass(predicate):
        return sum(value * value for point, value in enumerate(values)
                   if predicate(point))

    def find_outside(excluded):
        prefix = 0
        for bit in range(n):
            mask = (1 << (bit + 1)) - 1
            # This is M(prefix-zero) - M(prefix-zero intersect excluded).
            # Here excluded is the current affine hull (or the empty set).
            prefix_mass = mass(lambda point: point & mask == prefix)
            inside_mass = mass(lambda point:
                               point & mask == prefix and point in excluded)
            outside_mass = prefix_mass - inside_mass
            if not outside_mass:
                prefix |= 1 << bit
        return prefix

    origin = find_outside(set())
    columns = []
    while True:
        support_hull = set(affine_addresses(origin, columns))
        if sum(values[point] ** 2 for point in support_hull) == total_mass:
            break
        point = find_outside(support_hull)
        assert values[point] != 0 and point not in support_hull
        columns.append(point ^ origin)
    assert len(independent_binary_basis(columns)) == len(columns)

    scalar = values[origin]
    dimension = len(columns)
    linear, mixed = [], {}
    for column in columns:
        amplitude = values[origin ^ column]
        if amplitude not in (scalar, -scalar):
            return False
        linear.append(amplitude == -scalar)
    for i in range(dimension):
        for j in range(i):
            amplitude = values[origin ^ columns[i] ^ columns[j]]
            if amplitude not in (scalar, -scalar):
                return False
            mixed[i, j] = (amplitude == -scalar) ^ linear[i] ^ linear[j]

    candidate = [0] * (1 << n)
    for coordinate in range(1 << dimension):
        point, phase = origin, False
        for i, column in enumerate(columns):
            if (coordinate >> i) & 1:
                point ^= column
                phase ^= linear[i]
        for (i, j), coefficient in mixed.items():
            phase ^= bool(coefficient and ((coordinate >> i) & 1)
                          and ((coordinate >> j) & 1))
        candidate[point] = -scalar if phase else scalar
    residual = sum((old - new) ** 2 for old, new in zip(values, candidate))
    return residual == 0


def independent_support_and_anf_test(values, n):
    """Use complete bounded support and its full ANF, without mass descent."""
    support = [point for point, value in enumerate(values) if value]
    if not support:
        return True
    origin = support[0]
    basis = independent_binary_basis(point ^ origin for point in support)
    if len(support) != 1 << len(basis):
        return False
    phase_values = []
    for coordinate in range(1 << len(basis)):
        point = origin
        for bit, direction in enumerate(basis):
            if (coordinate >> bit) & 1:
                point ^= direction
        if values[point] not in (values[origin], -values[origin]):
            return False
        phase_values.append(int(values[point] == -values[origin]))
    for bit in range(len(basis)):
        for coordinate in range(1 << len(basis)):
            if (coordinate >> bit) & 1:
                phase_values[coordinate] ^= phase_values[coordinate ^ (1 << bit)]
    return all(not coefficient or monomial.bit_count() <= 2
               for monomial, coefficient in enumerate(phase_values))


def run_check():
    n, checked, accepted = 3, 0, 0
    for values in product((-1, 0, 1), repeat=1 << n):
        obtained = recognize_with_dense_affine_mass(values, n)
        expected = independent_support_and_anf_test(values, n)
        if obtained != expected:
            raise AssertionError({"values": values, "obtained": obtained,
                                  "expected": expected})
        checked += 1
        accepted += obtained
    assert checked == 6561 and accepted == 481
    return {
        "schema_version": 1,
        "success": True,
        "scope": "Bounded independent recognition-construction check",
        "boolean_variables": n,
        "amplitude_alphabet": [-1, 0, 1],
        "vectors_checked": checked,
        "gaussian_vectors_including_zero": accepted,
        "mismatches": 0,
        "arithmetic": "Exact integers",
        "recognizer": "Support-hull descent using dense affine-mass queries, quadratic interpolation, exact residual",
        "independent_comparison": "Direct affine-support test and full Mobius ANF",
        "production_module_imported": False,
        "boundary_assignments_enumerated": "Only the fixed eight-entry oracle in this verification script",
        "interpretation": "Finite evidence for the recognition construction; not a production benchmark or a general proof",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_check()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
