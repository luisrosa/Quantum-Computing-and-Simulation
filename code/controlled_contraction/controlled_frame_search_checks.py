#!/usr/bin/env python3
"""Independent finite checks of the local frame finder and its stated limits."""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

from controlled_cubic import Affine, add
from controlled_field_transport import pullback
from controlled_layered import phase_value
from controlled_transport_network import BlockFrame, frame_coordinates, recover_image_chart, recover_and_evaluate
from controlled_frame_search import LocalFactor, TreeDecomposition, assemble_physical, find_frames


IDENTITY = BlockFrame(3, 0b1011, "identity")
CUBE = BlockFrame(3, 0b1011, "cube")
CHOICES = (IDENTITY, CUBE)


def make_factor(scope, desired, image_phase=frozenset(), image_tests=()):
    frames = tuple(CHOICES[desired[i]] for i in scope)
    coordinates = frame_coordinates(frames)
    return LocalFactor(tuple(scope), pullback(image_phase, coordinates),
                       tuple(pullback(t.polynomial(), coordinates) for t in image_tests))


def direct_value(candidates, factors, kappa):
    n, phase, tests = assemble_physical(candidates, factors)
    if n > 12:
        raise ValueError("reference enumeration is limited to 12 physical bits")
    return kappa * sum(1 - 2 * phase_value(phase, x) for x in range(1 << n)
                       if all(not phase_value(q, x) for q in tests))


def exhaustive_local_choices(candidates, factors):
    allowed = []
    for choices in product(*(range(len(c)) for c in candidates)):
        if all(recover_image_chart(tuple(candidates[i][choices[i]] for i in f.scope), f.phase, f.tests)
               is not None for f in factors):
            allowed.append(choices)
    return allowed


def must_reject(operation):
    try:
        operation()
    except (ValueError, TypeError):
        return True
    raise AssertionError("invalid input was accepted")


def run_checks() -> dict:
    rng = random.Random(20261211)
    random_cases = 0
    feasible_cases = 0
    for trial in range(48):
        count = 2 + trial % 2
        candidates = tuple(CHOICES for _ in range(count))
        desired = tuple(rng.randrange(2) for _ in range(count))
        scopes = [(i, i + 1) for i in range(count - 1)]
        if count == 3 and trial % 3:
            scopes.append((0, 2))
        factors = []
        for scope in scopes:
            n = 3 * len(scope)
            terms = [0] + [1 << i for i in range(n)]
            terms += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
            image_phase = frozenset(t for t in terms if not rng.randrange(5))
            image_tests = [Affine(rng.randrange(1 << n), rng.randrange(2))
                           for _ in range(rng.randrange(4))]
            if image_tests and trial % 4 == 0:
                image_tests.append(image_tests[0])
            factors.append(make_factor(scope, desired, image_phase, image_tests))
        # Deliberately make some local factor formats incompatible.
        if trial % 6 == 0:
            factors += [LocalFactor((0,), frozenset(), tuple(frozenset({1 << i}) for i in range(3))),
                        make_factor((0,), (1,), image_tests=tuple(Affine(1 << i) for i in range(3)))]
        factors = tuple(factors)
        tree = TreeDecomposition((tuple(range(count)),), ())
        kappa = Fraction(rng.choice([-3, -1, 1, 5]), 1 << (3 * count))
        result = find_frames(candidates, factors, tree, kappa=kappa)
        exhaustive = exhaustive_local_choices(candidates, factors)
        assert (result["status"] == "exact") == bool(exhaustive)
        if exhaustive:
            assert result["frame_choices"] in exhaustive
            assert result["value"] == direct_value(candidates, factors, kappa)
            feasible_cases += 1
        else:
            assert result["status"] == "no_local_certificate" and result["value"] is None
        random_cases += 1

    # Cross-factor phase cancellation lies outside a factorwise certificate.
    factors = (LocalFactor((0,), frozenset({7})), LocalFactor((0,), frozenset({7})))
    candidates = ((IDENTITY,),)
    tree = TreeDecomposition(((0,),), ())
    local_failure = find_frames(candidates, factors, tree, kappa=Fraction(1, 8))
    assert local_failure["status"] == "no_local_certificate"
    n, phase, tests = assemble_physical(candidates, factors)
    global_result = recover_and_evaluate((IDENTITY,), phase, tests, kappa=Fraction(1, 8))
    assert global_result["value"] == 1

    # Constant signs, empty registers, and inconsistent affine support.
    zero_register = find_frames((), (LocalFactor((), frozenset({0})),),
                               TreeDecomposition(((),), ()), kappa=Fraction(3, 7))
    assert zero_register["value"] == Fraction(-3, 7)
    empty_support = find_frames(((IDENTITY,),),
                               (LocalFactor((0,), tests=(frozenset({0}),)),),
                               TreeDecomposition(((0,),), ()))
    assert empty_support["value"] == 0 and empty_support["work"]["gauss_calls"] == 0

    capped = find_frames((CHOICES,), (), TreeDecomposition(((0,),), ()), max_assignments=1)
    assert capped["status"] == "unresolved" and capped["value"] is None
    assert capped["work"]["local_candidates_checked"] == capped["work"]["bag_assignments_checked"] == 0
    bad_cases = [
        lambda: find_frames((CHOICES,), (), TreeDecomposition(((),), ())),
        lambda: find_frames((CHOICES, CHOICES), (), TreeDecomposition(((0,), (1,)), ())),
        lambda: find_frames((CHOICES,) * 3, (),
                            TreeDecomposition(((0, 1), (1, 2), (0, 2)), ((0, 1), (1, 2)))),
        lambda: find_frames((CHOICES,) * 2, (LocalFactor((0, 1)),),
                            TreeDecomposition(((0,), (1,)), ((0, 1),))),
        lambda: find_frames((CHOICES,), (LocalFactor((0,), frozenset({1 << 3})),),
                            TreeDecomposition(((0,),), ())),
        lambda: find_frames(((BlockFrame(3, 0b1001, "cube"),),), (),
                            TreeDecomposition(((0,),), ())),
        lambda: find_frames((CHOICES,), (), TreeDecomposition(((0,),), ()), max_assignments=-1),
    ]
    rejected = sum(must_reject(operation) for operation in bad_cases)

    # One connected forty-block cycle with an extra chord.  Its affine image
    # support has only three free bits, but no physical assignment is enumerated.
    count = 40
    candidates = (CHOICES,) * count
    desired = tuple(int(i % 3 != 1) for i in range(count))
    potentials = tuple(i % 8 for i in range(count))
    edges = [(i, i + 1) for i in range(count - 1)] + [(0, count - 1), (0, count // 2)]
    factors = []
    for a, b in edges:
        shift = potentials[a] ^ potentials[b]
        image_tests = tuple(Affine((1 << j) | (1 << (3 + j)), shift >> j & 1) for j in range(3))
        # On the known affine support, this is t0*(t1+1), of bias 1/2.
        image_phase = frozenset({1 | (1 << 4)}) if (a, b) == (2, 3) else frozenset()
        factors.append(make_factor((a, b), desired, image_phase, image_tests))
    tree = TreeDecomposition(tuple((0, i, i + 1) for i in range(1, count - 1)),
                             tuple((i, i + 1) for i in range(count - 3)))
    large = find_frames(candidates, tuple(factors), tree, kappa=Fraction(1, 8), max_assignments=1000)
    assert large["status"] == "exact" and large["value"] == Fraction(1, 2)
    assert large["frame_choices"] == desired
    assert large["work"]["width"] == 2 and large["work"]["gauss_calls"] == 1
    assert large["evaluation"]["free_dimension"] == 3
    assert large["work"]["candidate_assignment_product"] == 1 << count
    assert large["work"]["local_candidates_checked"] == 164
    assert large["work"]["bag_assignments_checked"] == 304
    return {"all_checks_passed": True, "small_cases_against_exhaustive_frame_search": random_cases,
            "small_exact_values_against_physical_enumeration": feasible_cases,
            "local_failure_does_not_imply_global_failure": True,
            "zero_register_and_inconsistent_support_checked": True,
            "cap_checked_before_enumeration": True, "invalid_inputs_rejected": rejected,
            "connected_cycle_with_chord": {"blocks": count, "binary_variables": large["variables"],
                "value": str(large["value"]), "free_dimension": large["evaluation"]["free_dimension"],
                "physical_assignment_enumeration": False, **large["work"]},
            "scope": "Complete finite search only for the supplied factorwise frames and tree decomposition."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_checks()
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
