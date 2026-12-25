#!/usr/bin/env python3
"""Bounded deterministic diagnostics for supplied and recovered transport networks.

Usage: python controlled_transport_network_checks.py --output-dir diagnostics
"""
from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random

from controlled_cubic import Affine, add, gf2_rank
from controlled_field_transport import pullback, same_polynomial_span
from controlled_layered import phase_value
from controlled_residual import certificate_data
from controlled_transport_network import (
    AffineFrameChange, AffineTransition, BlockFrame, FrameCertificate,
    affine_transition_equations, compose_affine_changes, compose_transitions,
    evaluate_image_chart, evaluate_network, frame_coordinates, recover_and_evaluate,
    recover_image_chart, verify_frame_certificate,
)


def brute(phase, tests, n, kappa):
    return Fraction(kappa) * sum(1 - 2 * phase_value(phase, x)
                                for x in range(1 << n)
                                if all(phase_value(q, x) == 0 for q in tests))


def physical_data(certificate):
    G = frame_coordinates(certificate.blocks, affine_changes=certificate.affine_changes)
    return pullback(certificate.image_phase, G), tuple(pullback(q.polynomial(), G) for q in certificate.image_tests)


def summary(result):
    names = ("status", "reason", "binary_variables", "image_test_rows", "affine_rank",
             "free_dimension", "gauss_calls", "residual_quadratic_rank", "block_count",
             "frame_certificate_verified")
    out = {key: result[key] for key in names if key in result}
    out.update({key: str(result[key]) if result.get(key) is not None else None
                for key in ("value", "kappa", "normalization")})
    return out


def exhaustive_small():
    blocks = (BlockFrame(3, 0b1011, "cube"),)
    monomials = (0, 1, 2, 4, 3, 5, 6)
    count = 0
    for phase_bits in range(1 << len(monomials)):
        R = frozenset(m for i, m in enumerate(monomials) if phase_bits >> i & 1)
        for mask in range(8):
            for const in (0, 1):
                q = Affine(mask, const)
                certificate = FrameCertificate(blocks, R, (q,))
                physical_phase, physical_tests = physical_data(certificate)
                answer = evaluate_network(physical_phase, physical_tests, certificate, kappa=Fraction(3, 8))
                assert answer["value"] == brute(physical_phase, physical_tests, 3, Fraction(3, 8))
                recovered = recover_image_chart(blocks, physical_phase, physical_tests)
                assert recovered is not None and recovered.image_phase == R and recovered.image_tests == (q,)
                count += 1
    return {"all_GF8_cube_quadratic_image_phases_and_one_affine_test": count}


def random_change(rng, n):
    rows = [1 << i for i in range(n)]
    for _ in range(3 * n):
        i, j = rng.sample(range(n), 2)
        rows[i] ^= rows[j]
    return AffineFrameChange(tuple(rows), rng.randrange(1 << n))


def random_small(seed):
    rng = random.Random(seed)
    choices = (((3, 0b1011), (3, 0b1101)), ((1, 0b11), (5, 0b100101)),
               ((3, 0b1011), (5, 0b100101)), ((1, 0b11), (3, 0b1011)))
    count = 0
    inconsistent = 0
    for _ in range(96):
        blocks = tuple(BlockFrame(m, modulus, rng.choice(("identity", "cube")))
                       for m, modulus in rng.choice(choices))
        n = sum(b.m for b in blocks)
        changes = (random_change(rng, n), random_change(rng, n))
        monomials = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        R = frozenset(m for m in monomials if rng.randrange(4) == 0)
        equations = tuple(Affine(rng.randrange(1 << n), rng.randrange(2))
                          for _ in range(rng.randrange(n + 3)))
        certificate = FrameCertificate(blocks, R, equations, changes)
        Q, tests = physical_data(certificate)
        tests = list(tests)
        if len(tests) >= 2:
            for _ in range(2 * len(tests)):
                i, j = rng.sample(range(len(tests)), 2)
                tests[i] = add(tests[i], tests[j])
            tests.append(add(tests[0], tests[1]))
        tests.append(frozenset())
        tests = tuple(tests)
        kappa = Fraction(rng.choice((-5, -1, 0, 1, 3)), 1 << n)
        answer = evaluate_network(Q, tests, certificate, kappa=kappa)
        recovered = recover_image_chart(blocks, Q, tests, affine_changes=changes)
        assert recovered is not None and recovered.image_phase == R
        rebuilt = evaluate_network(Q, tests, recovered, kappa=kappa)
        direct = brute(Q, tests, n, kappa)
        assert answer["value"] == rebuilt["value"] == direct
        assert frame_coordinates(blocks, affine_changes=changes) == frame_coordinates(
            blocks, affine_changes=(compose_affine_changes(changes, n),))
        inconsistent += answer["reason"] == "inconsistent_affine_system"
        count += 1
    return {"seed": seed, "random_mixed_field_networks": count,
            "inconsistent_random_systems": inconsistent,
            "complete_phase_and_test_recovery_checked": True,
            "affine_frame_compositions_checked": count}


def reject(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError("invalid certificate was accepted")


def boundaries():
    blocks = (BlockFrame(3, 0b1011),)
    certificate = FrameCertificate(blocks, frozenset({0}), (Affine(1, 1), Affine(1, 1), Affine()))
    Q, tests = physical_data(certificate)
    answer = evaluate_network(Q, tests, certificate, kappa=Fraction(-3, 7))
    assert answer["value"] == Fraction(12, 7) and answer["free_dimension"] == 2
    reject(lambda: evaluate_network(add(Q, frozenset({0})), tests, certificate))
    reject(lambda: evaluate_network(Q, tests, replace(certificate, image_tests=(Affine(1),))))
    reject(lambda: frame_coordinates((BlockFrame(3, 0b1001),)))
    reject(lambda: frame_coordinates((BlockFrame(2, 0b111),)))
    reject(lambda: frame_coordinates(blocks, affine_changes=(AffineFrameChange((1, 2, 0)),)))
    reject(lambda: evaluate_network(Q, tests, certificate, kappa=0.5))
    reject(lambda: recover_image_chart(blocks, Q, (frozenset({7}),)))
    reject(lambda: evaluate_image_chart(2, frozenset(), (Affine(4),)))
    # Literal fixed-frame membership can fail despite the input being small.
    identity2 = (BlockFrame(1, 3), BlockFrame(1, 3))
    assert recover_image_chart(identity2, frozenset(), (frozenset({3}),)) is None
    identity3 = identity2 + (BlockFrame(1, 3),)
    assert recover_image_chart(identity3, frozenset({7}), ()) is None
    missing = recover_and_evaluate(identity3, frozenset({7}), ())
    assert missing["status"] == "unresolved" and missing["value"] is None
    # Scalar empty product and contradictory constant equation.
    empty = FrameCertificate((), frozenset({0}), ())
    scalar = evaluate_network(frozenset({0}), (), empty, kappa=Fraction(2, 5))
    assert scalar["value"] == Fraction(-2, 5) and scalar["free_dimension"] == 0
    contradictory = FrameCertificate((), frozenset(), (Affine(0, 1),))
    zero = evaluate_network(frozenset(), (frozenset({0}),), contradictory, kappa=Fraction(7, 11))
    assert zero["value"] == 0 and zero["gauss_calls"] == 0
    return {"invalid_certificates_rejected": 8, "outside_fixed_format_examples": 2,
            "constant_sign_and_redundant_rows": summary(answer),
            "empty_scalar": summary(scalar), "constant_contradiction": summary(zero)}


def transition_checks():
    blocks = (BlockFrame(3, 0b1011), BlockFrame(3, 0b1101, "identity"), BlockFrame(3, 0b1011))
    first = AffineTransition(0, 1, (1, 1, 0), 6)  # Deliberately rank deficient.
    second = AffineTransition(1, 2, (3, 4, 1), 5)
    composite = compose_transitions(first, second, blocks)
    original = affine_transition_equations(blocks, (first, second))
    replaced = affine_transition_equations(blocks, (first, composite))
    assert same_polynomial_span(tuple(q.polynomial() for q in original),
                                tuple(q.polynomial() for q in replaced))
    R = frozenset({1 | (1 << 8), (1 << 1) | (1 << 5), 0})
    old_cert = FrameCertificate(blocks, R, original)
    new_cert = FrameCertificate(blocks, R, replaced)
    Q, tests = physical_data(old_cert)
    answer = evaluate_network(Q, tests, old_cert, kappa=Fraction(1, 512))
    rewritten = evaluate_network(Q, tests, new_cert, kappa=Fraction(1, 512))
    assert answer["value"] == rewritten["value"] == brute(Q, tests, 9, Fraction(1, 512))
    assert answer["free_dimension"] == 3
    # Self-loop XOR cancellation must retain an inconsistent affine shift.
    loop = AffineTransition(0, 0, (1, 2, 4), 1)
    loop_tests = affine_transition_equations(blocks, (loop,))
    assert loop_tests[0] == Affine(0, 1)
    bad = FrameCertificate(blocks, frozenset(), loop_tests)
    p, qs = physical_data(bad)
    zero = evaluate_network(p, qs, bad)
    assert zero["value"] == 0 and zero["gauss_calls"] == 0
    return {"rank_deficient_transition_composition": summary(answer),
            "composed_equation_spans_equal": True,
            "inconsistent_self_loop": summary(zero)}


def coupled_cycle(block_count):
    blocks = tuple(BlockFrame(3, 0b1011 if i % 2 == 0 else 0b1101,
                              "identity" if i % 3 == 1 else "cube") for i in range(block_count))
    equations = []
    for i in range(block_count):
        j = (i + 1) % block_count
        equations.append(Affine((1 << (3 * i)) ^ (1 << (3 * j)) ^ (1 << (3 * i + 1))))
    equations.append(Affine(sum(1 << (3 * i) for i in range(block_count))))
    phase = frozenset([(1 << (3 * i)) | (1 << (3 * i + 2)) for i in range(block_count)]
                      + [1 | (1 << (3 * (block_count - 1)))])
    return FrameCertificate(blocks, phase, tuple(equations))


def scalable_networks():
    records = []
    for block_count in (4, 12, 24):
        certificate = coupled_cycle(block_count)
        Q, tests = physical_data(certificate)
        n = certificate.n
        kappa = Fraction(1, 1 << n)
        result = evaluate_network(Q, tests, certificate, kappa=kappa)
        recovered = recover_image_chart(certificate.blocks, Q, tests)
        assert recovered is not None and recovered.image_phase == certificate.image_phase
        rebuilt = evaluate_network(Q, tests, recovered, kappa=kappa)
        expected = Fraction(1, 1 << (2 * block_count))
        assert result["value"] == rebuilt["value"] == expected
        assert result["affine_rank"] == block_count + 1
        assert result["free_dimension"] == 2 * block_count - 1
        assert result["residual_quadratic_rank"] == 2 * block_count - 2
        assert result["normalization"] == Fraction(1, 1 << (block_count + 1))
        if block_count == 4:
            assert brute(Q, tests, n, kappa) == expected
        records.append({"blocks": block_count, "coupling": "one cycle plus a global parity constraint and a cross-block quadratic phase",
                        "source_kappa": str(kappa), "expected": str(expected),
                        "fixed_frame_recovery_succeeded": True,
                        "physical_phase_degree": max((m.bit_count() for m in Q), default=0),
                        "enumerated_physical_assignments": (1 << n) if block_count == 4 else 0,
                        "result": summary(result)})
    return records


def run_checks(output_dir: Path):
    seed = 271828
    report = {"all_checks_passed": True, "exhaustive": exhaustive_small(),
              "random": random_small(seed), "boundaries": boundaries(),
              "transitions": transition_checks(), "scalable_networks": scalable_networks(),
              "source_sha256": hashlib.sha256(Path(__file__).with_name("controlled_transport_network.py").read_bytes()).hexdigest(),
              "scope": "Verified supplied block frames and complete recovery in their literal affine-test/quadratic-phase format; no field or frame discovery claim."}
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "controlled_transport_network_checks.json").write_text(json.dumps(report, indent=2) + "\n")
    example = coupled_cycle(4)
    Q, tests = physical_data(example)
    (output_dir / "controlled_transport_network_example.json").write_text(json.dumps(certificate_data({
        "certificate": example, "physical_phase": Q, "physical_tests": tests,
        "kappa": Fraction(1, 1 << example.n)}), indent=2) + "\n")
    return {"all_checks_passed": True, "exhaustive": report["exhaustive"], "random": report["random"],
            "scalable_block_counts": [r["blocks"] for r in report["scalable_networks"]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(run_checks(args.output_dir), indent=2))
