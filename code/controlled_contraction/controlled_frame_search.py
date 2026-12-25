#!/usr/bin/env python3
"""Find local Gaussian transport frames on a supplied tree decomposition.

Candidates are explicit verified block permutations from controlled_transport_network.
A local factor is a sign phase and a list of zero tests, written in coordinates
of its declared block scope.  The search is complete only for this factorwise
certificate format and the finite supplied candidate lists.  It does not infer
a block partition, factorization, tree decomposition, or hidden finite field.

Candidate and bag counts are checked before exponential enumeration.  Failure
of a local certificate is not a zero value or a complexity lower bound.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod
from typing import Iterable

from controlled_cubic import Affine, Poly, add, bits
from controlled_transport_network import (
    BlockFrame, FrameCertificate, frame_coordinates,
    recover_image_chart, evaluate_network,
)


@dataclass(frozen=True)
class LocalFactor:
    scope: tuple[int, ...]
    phase: Poly = frozenset()
    tests: tuple[Poly, ...] = ()


@dataclass(frozen=True)
class TreeDecomposition:
    bags: tuple[tuple[int, ...], ...]
    edges: tuple[tuple[int, int], ...]


def _validate_poly(p: Poly, n: int, degree: int) -> None:
    if not isinstance(p, frozenset) or any(not isinstance(m, int) or m < 0
                                          or m.bit_length() > n or m.bit_count() > degree
                                          for m in p):
        raise ValueError("invalid local Boolean ANF")


def _validate_tree(tree: TreeDecomposition, count: int,
                   factors: tuple[LocalFactor, ...]):
    if not tree.bags:
        raise ValueError("a nonempty tree decomposition is required")
    bag_sets = []
    for bag in tree.bags:
        if tuple(sorted(set(bag))) != bag or any(not isinstance(i, int) or i < 0 or i >= count
                                                  for i in bag):
            raise ValueError("bag entries must be sorted distinct block indices")
        bag_sets.append(set(bag))
    if set().union(*bag_sets) != set(range(count)):
        raise ValueError("the decomposition does not cover every block")
    size = len(tree.bags)
    if len(tree.edges) != size - 1:
        raise ValueError("the bag graph must be a tree")
    adjacent = [set() for _ in range(size)]
    for a, b in tree.edges:
        if (not isinstance(a, int) or not isinstance(b, int) or a == b
                or min(a, b) < 0 or max(a, b) >= size or b in adjacent[a]):
            raise ValueError("invalid or repeated tree edge")
        adjacent[a].add(b)
        adjacent[b].add(a)
    parent = [-1] * size
    order = [0]
    seen = {0}
    for a in order:
        for b in sorted(adjacent[a]):
            if b in seen:
                continue
            parent[b] = a
            seen.add(b)
            order.append(b)
    if len(order) != size:
        raise ValueError("bag graph is disconnected")
    for variable in range(count):
        containing = {i for i, bag in enumerate(bag_sets) if variable in bag}
        start = min(containing)
        reached = {start}
        queue = [start]
        for node in queue:
            for neighbor in adjacent[node] & containing:
                if neighbor not in reached:
                    reached.add(neighbor)
                    queue.append(neighbor)
        if reached != containing:
            raise ValueError("bags violate the running-intersection condition")
    owners = []
    for factor in factors:
        owner = next((i for i, bag in enumerate(bag_sets) if set(factor.scope) <= bag), None)
        if owner is None:
            raise ValueError("a factor scope has no containing bag")
        owners.append(owner)
    return parent, order, owners


def _lift_poly(p: Poly, coordinates: tuple[int, ...]) -> Poly:
    return frozenset(sum(1 << coordinates[i] for i in bits(m)) for m in p)


def _lift_affine(a: Affine, coordinates: tuple[int, ...]) -> Affine:
    return Affine(sum(1 << coordinates[i] for i in bits(a.mask)), a.const)


def _embedding(scope: tuple[int, ...], sizes: tuple[int, ...], offsets: tuple[int, ...]):
    return tuple(offsets[i] + j for i in scope for j in range(sizes[i]))


def assemble_physical(candidates: tuple[tuple[BlockFrame, ...], ...],
                      factors: tuple[LocalFactor, ...]):
    """Embed the declared local factors, preserving every constant coefficient."""
    sizes = tuple(c[0].m for c in candidates)
    offsets = tuple(sum(sizes[:i]) for i in range(len(sizes)))
    phase = frozenset()
    tests = []
    for factor in factors:
        coordinates = _embedding(factor.scope, sizes, offsets)
        phase = add(phase, _lift_poly(factor.phase, coordinates))
        tests.extend(_lift_poly(p, coordinates) for p in factor.tests)
    return sum(sizes), phase, tuple(tests)


def find_frames(candidates: tuple[tuple[BlockFrame, ...], ...],
                factors: tuple[LocalFactor, ...], tree: TreeDecomposition, *,
                kappa: Fraction = Fraction(1), max_assignments: int = 100000) -> dict:
    """Find and verify a compatible assignment, then evaluate one Gaussian sum.

    The cap counts every local candidate tuple and bag assignment scheduled for
    inspection.  It is checked before either table is expanded.  Polynomial
    validation, elimination, table lookup, reconstruction, and final verification
    are additional charged work, not counted as assignment enumeration.
    """
    if not isinstance(kappa, (int, Fraction)):
        raise ValueError("normalization must be an exact rational")
    if not isinstance(max_assignments, int) or max_assignments < 0:
        raise ValueError("max_assignments must be a nonnegative integer")
    count = len(candidates)
    sizes = []
    for choices in candidates:
        if not choices:
            raise ValueError("each block needs at least one candidate frame")
        if len({frame.m for frame in choices}) != 1:
            raise ValueError("all candidates of a block must have the same dimension")
        for frame in choices:
            frame_coordinates((frame,))  # Verify each declared bijection before use.
        sizes.append(choices[0].m)
    sizes = tuple(sizes)
    for factor in factors:
        if tuple(sorted(set(factor.scope))) != factor.scope or any(
                not isinstance(i, int) or i < 0 or i >= count for i in factor.scope):
            raise ValueError("factor scopes must be sorted distinct block indices")
        local_n = sum(sizes[i] for i in factor.scope)
        _validate_poly(factor.phase, local_n, 4)
        for test in factor.tests:
            _validate_poly(test, local_n, 2)
    parent, order, owners = _validate_tree(tree, count, factors)
    planned_local = sum(prod(len(candidates[i]) for i in factor.scope) for factor in factors)
    planned_bags = sum(prod(len(candidates[i]) for i in bag) for bag in tree.bags)
    work = {"planned_local_candidates": planned_local, "planned_bag_assignments": planned_bags,
            "local_candidates_checked": 0, "bag_assignments_checked": 0,
            "width": max(len(bag) for bag in tree.bags) - 1,
            "candidate_assignment_product": prod(len(c) for c in candidates),
            "assignment_cap": max_assignments, "gauss_calls": 0}
    if planned_local + planned_bags > max_assignments:
        return {"status": "unresolved", "value": None, "reason": "assignment_cap", "work": work}
    tables = []
    for factor in factors:
        allowed = {}
        for choices in product(*(range(len(candidates[i])) for i in factor.scope)):
            local_frames = tuple(candidates[i][choice] for i, choice in zip(factor.scope, choices))
            certificate = recover_image_chart(local_frames, factor.phase, factor.tests)
            work["local_candidates_checked"] += 1
            if certificate is not None:
                allowed[choices] = certificate
        tables.append(allowed)
    factors_at = [[] for _ in tree.bags]
    children = [[] for _ in tree.bags]
    for factor_id, owner in enumerate(owners):
        factors_at[owner].append(factor_id)
    for child, par in enumerate(parent):
        if par >= 0:
            children[par].append(child)
    separators = [tuple(sorted(set(tree.bags[i]) & set(tree.bags[parent[i]])))
                  if parent[i] >= 0 else () for i in range(len(tree.bags))]
    # Messages map a separator choice to one witness bag assignment.  Existence,
    # not the number of frame assignments, is what this dynamic program computes.
    messages = [{} for _ in tree.bags]
    for node in reversed(order):
        bag = tree.bags[node]
        for values in product(*(range(len(candidates[i])) for i in bag)):
            work["bag_assignments_checked"] += 1
            assignment = dict(zip(bag, values))
            if any(tuple(assignment[i] for i in factors[f].scope) not in tables[f]
                   for f in factors_at[node]):
                continue
            if any(tuple(assignment[i] for i in separators[ch]) not in messages[ch]
                   for ch in children[node]):
                continue
            key = tuple(assignment[i] for i in separators[node])
            messages[node].setdefault(key, values)
    if () not in messages[0]:
        return {"status": "no_local_certificate", "value": None,
                "reason": "no_assignment_in_declared_local_format", "work": work}
    choices = [-1] * count
    queue = [(0, ())]
    for node, key in queue:
        values = messages[node][key]
        assignment = dict(zip(tree.bags[node], values))
        for i, choice in assignment.items():
            if choices[i] >= 0 and choices[i] != choice:
                raise ArithmeticError("inconsistent recovered frame assignment")
            choices[i] = choice
        for child in children[node]:
            queue.append((child, tuple(assignment[i] for i in separators[child])))
    if any(choice < 0 for choice in choices):
        raise ArithmeticError("a block was omitted by the reconstruction")
    selected = tuple(candidates[i][choice] for i, choice in enumerate(choices))
    offsets = tuple(sum(sizes[:i]) for i in range(count))
    image_phase = frozenset()
    image_tests = []
    for factor_id, factor in enumerate(factors):
        key = tuple(choices[i] for i in factor.scope)
        local = tables[factor_id][key]
        coordinates = _embedding(factor.scope, sizes, offsets)
        image_phase = add(image_phase, _lift_poly(local.image_phase, coordinates))
        image_tests.extend(_lift_affine(eq, coordinates) for eq in local.image_tests)
    certificate = FrameCertificate(selected, image_phase, tuple(image_tests))
    n, physical_phase, physical_tests = assemble_physical(candidates, factors)
    evaluation = evaluate_network(physical_phase, physical_tests, certificate, kappa=Fraction(kappa))
    work["gauss_calls"] = evaluation["gauss_calls"]
    return {"status": "exact", "value": evaluation["value"], "reason": "verified_local_frame_assignment",
            "frame_choices": tuple(choices), "certificate": certificate, "variables": n,
            "work": work, "evaluation": evaluation}
