#!/usr/bin/env python3
"""Verified polynomial transport for a closed network of supplied field frames.

Each physical block is mapped by identity or cubing in a supplied, verified
odd-degree binary field.  Optional invertible affine changes mix the image
coordinates.  The physical tests must span the pullbacks of an affine image
system, including constants, and the complete physical phase must pull back
from a quadratic image phase.  One affine solve and one quadratic Gauss sum
then evaluate the unnormalized target exactly.

recover_image_chart finds the unique affine tests and quadratic image phase
for FIXED verified frames by polynomial coefficient elimination.  It returns
None outside that literal fixed-frame format; it does not discover fields,
search hidden frames, or decide generic circuit equivalence.

Public API: BlockFrame, FrameCertificate, frame_coordinates,
recover_image_chart, evaluate_network, evaluate_image_chart,
recover_and_evaluate, affine_transition_equations, compose_transitions.
Run diagnostics with controlled_transport_network_checks.py.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Iterable

from controlled_cubic import Affine, Poly, add, bits, gf2_rank, mul, quadratic_rank, substitute
from controlled_field_transport import (
    map_coordinates, pullback, same_polynomial_span, verify_field,
)
from controlled_layered import affine_solution, quadratic_bias


@dataclass(frozen=True)
class BlockFrame:
    m: int
    modulus: int
    kind: str = "cube"

    @property
    def dimension(self) -> int:
        return self.m


@dataclass(frozen=True)
class AffineFrameChange:
    """An invertible global image-coordinate change v -> rows*v + shift."""
    rows: tuple[int, ...]
    shift: int = 0


@dataclass(frozen=True)
class FrameCertificate:
    blocks: tuple[BlockFrame, ...]
    image_phase: Poly
    image_tests: tuple[Affine, ...]
    affine_changes: tuple[AffineFrameChange, ...] = ()

    @property
    def n(self) -> int:
        return sum(block.m for block in self.blocks)


def _poly(p: Poly, n: int, degree: int) -> None:
    if not isinstance(p, frozenset) or any(not isinstance(m, int) or m < 0
            or m.bit_length() > n or m.bit_count() > degree for m in p):
        raise ValueError("invalid explicit Boolean ANF")


def _test(test: Affine, n: int) -> None:
    if (not isinstance(test, Affine) or not isinstance(test.mask, int)
            or test.mask < 0 or test.mask.bit_length() > n or test.const not in (0, 1)):
        raise ValueError("invalid affine image test")


def _xor_selected(rows: tuple[int, ...], mask: int) -> int:
    out = 0
    for j in bits(mask):
        out ^= rows[j]
    return out


def compose_affine_changes(changes: Iterable[AffineFrameChange], n: int) -> AffineFrameChange:
    """Compose chronological invertible changes, verifying every supplied step."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("invalid coordinate dimension")
    current = AffineFrameChange(tuple(1 << i for i in range(n)), 0)
    for change in changes:
        if (not isinstance(change, AffineFrameChange) or len(change.rows) != n
                or any(not isinstance(row, int) or row < 0 or row.bit_length() > n for row in change.rows)
                or not isinstance(change.shift, int) or change.shift < 0 or change.shift.bit_length() > n
                or gf2_rank(list(change.rows)) != n):
            raise ValueError("each frame change must be a supplied affine bijection")
        rows = tuple(_xor_selected(current.rows, row) for row in change.rows)
        shift = sum((((row & current.shift).bit_count() & 1) ^ (change.shift >> i & 1)) << i
                    for i, row in enumerate(change.rows))
        current = AffineFrameChange(rows, shift)
    return current


def frame_coordinates(blocks: Iterable[BlockFrame], *,
                      affine_changes: Iterable[AffineFrameChange] = ()) -> tuple[Poly, ...]:
    """Verify the supplied bijective frames and return their coordinate ANFs."""
    blocks = tuple(blocks)
    coordinates = []
    offset = 0
    fields = set()
    for block in blocks:
        if not isinstance(block, BlockFrame):
            raise ValueError("frames must be BlockFrame objects")
        key = (block.m, block.modulus)
        if key not in fields:
            verify_field(*key)
            fields.add(key)
        coordinates.extend(map_coordinates(block.kind, block.m, block.modulus, offset))
        offset += block.m
    change = compose_affine_changes(affine_changes, offset)
    original = tuple(coordinates)
    return tuple(add(*(original[j] for j in bits(row)),
                     frozenset({0}) if change.shift >> i & 1 else frozenset())
                 for i, row in enumerate(change.rows))


def _physical_input(phase: Poly, tests: tuple[Poly, ...], n: int) -> None:
    _poly(phase, n, 4)
    for q in tests:
        _poly(q, n, 2)


def verify_frame_certificate(physical_phase: Poly, physical_tests: Iterable[Poly],
                             certificate: FrameCertificate) -> tuple[Poly, ...]:
    """Verify full test-span equality and the complete constant-sensitive phase."""
    coordinates = frame_coordinates(certificate.blocks, affine_changes=certificate.affine_changes)
    n = len(coordinates)
    tests = tuple(physical_tests)
    _physical_input(physical_phase, tests, n)
    _poly(certificate.image_phase, n, 2)
    for q in certificate.image_tests:
        _test(q, n)
    canonical = tuple(pullback(q.polynomial(), coordinates) for q in certificate.image_tests)
    if not same_polynomial_span(canonical, tests):
        raise ValueError("physical test span does not match the affine image system, including constants")
    if pullback(certificate.image_phase, coordinates) != physical_phase:
        raise ValueError("the quadratic image phase does not equal the complete physical phase")
    return coordinates


def _affine_images(n: int, columns: tuple[int, ...], offset: int) -> tuple[Affine, ...]:
    return tuple(Affine(sum(1 << j for j, v in enumerate(columns) if v >> i & 1), offset >> i & 1)
                 for i in range(n))


def evaluate_image_chart(n: int, image_phase: Poly, image_tests: Iterable[Affine], *,
                         kappa: Fraction = Fraction(1)) -> dict:
    """Evaluate declared IMAGE data; this alone does not verify physical frames.

    Each Affine equation is q.value(u)==0, so its const field is its right-hand
    side.  The affine parametrization is injective and contributes no extra
    multiplicity.  quadratic_bias is normalized only on its free coordinates.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("invalid image dimension")
    if not isinstance(kappa, (int, Fraction)):
        raise ValueError("kappa must be an exact rational")
    _poly(image_phase, n, 2)
    tests = tuple(image_tests)
    for q in tests:
        _test(q, n)
    coefficient_rank = gf2_rank([q.mask for q in tests])
    solution = affine_solution(tests, n)
    if solution is None:
        return {"status": "exact", "value": Fraction(0), "reason": "inconsistent_affine_system",
                "binary_variables": n, "image_test_rows": len(tests), "affine_rank": coefficient_rank,
                "free_dimension": None, "gauss_calls": 0, "kappa": Fraction(kappa),
                "normalization": None, "offset": None, "basis_columns": None,
                "residual_phase": None, "residual_quadratic_rank": None}
    offset, columns, rank = solution
    if rank != coefficient_rank or len(columns) != n - rank:
        raise ArithmeticError("affine solution dimension disagrees with its rank")
    images = _affine_images(n, columns, offset)
    residual = substitute(image_phase, list(images))
    free = len(columns)
    normalization = Fraction(kappa) * (1 << free)
    value = normalization * quadratic_bias(residual, free)
    return {"status": "exact", "value": value, "reason": "affine_gauss",
            "binary_variables": n, "image_test_rows": len(tests), "affine_rank": rank,
            "free_dimension": free, "gauss_calls": 1, "kappa": Fraction(kappa),
            "normalization": normalization, "offset": offset, "basis_columns": columns,
            "residual_phase": residual, "residual_quadratic_rank": quadratic_rank(residual, free)}


def evaluate_network(physical_phase: Poly, physical_tests: Iterable[Poly],
                      certificate: FrameCertificate, *, kappa: Fraction = Fraction(1)) -> dict:
    """Verify the supplied physical-to-image certificate, then evaluate exactly."""
    tests = tuple(physical_tests)
    coordinates = verify_frame_certificate(physical_phase, tests, certificate)
    result = evaluate_image_chart(len(coordinates), certificate.image_phase,
                                   certificate.image_tests, kappa=kappa)
    result.update(physical_test_rows=len(tests), physical_phase_terms=len(physical_phase),
                  block_count=len(certificate.blocks), frame_certificate_verified=True)
    return result


class _CoefficientBasis:
    """Sparse coefficient-space elimination; no truth table is constructed."""
    def __init__(self, columns: Iterable[Poly]):
        self.pivots: dict[int, tuple[Poly, int]] = {}
        for i, column in enumerate(columns):
            row, coefficients = column, 1 << i
            while row:
                pivot = max(row)
                if pivot not in self.pivots:
                    self.pivots[pivot] = row, coefficients
                    break
                previous, combination = self.pivots[pivot]
                row, coefficients = add(row, previous), coefficients ^ combination
            if not row:
                raise ArithmeticError("pullback columns of a verified bijection are not independent")

    def solve(self, target: Poly) -> int | None:
        coefficients = 0
        while target:
            pivot = max(target)
            if pivot not in self.pivots:
                return None
            row, combination = self.pivots[pivot]
            target, coefficients = add(target, row), coefficients ^ combination
        return coefficients


def recover_image_chart(blocks: Iterable[BlockFrame], physical_phase: Poly,
                         physical_tests: Iterable[Poly], *,
                         affine_changes: Iterable[AffineFrameChange] = ()) -> FrameCertificate | None:
    """Complete polynomial recovery for the supplied, FIXED literal frame format.

    Each test is solved in span(1,G_i), and the phase in span(1,G_i,G_i*G_j).
    Solutions are unique because the verified frame is bijective.  None means
    this literal frame format fails; it is not a complexity or impossibility
    claim about other frames or phases equivalent only on the feasible set.
    """
    blocks, changes = tuple(blocks), tuple(affine_changes)
    coordinates = frame_coordinates(blocks, affine_changes=changes)
    n = len(coordinates)
    tests = tuple(physical_tests)
    _physical_input(physical_phase, tests, n)
    affine_columns = (frozenset({0}),) + coordinates
    affine_basis = _CoefficientBasis(affine_columns)
    image_tests = []
    for q in tests:
        coefficients = affine_basis.solve(q)
        if coefficients is None:
            return None
        image_tests.append(Affine(coefficients >> 1, coefficients & 1))
    pairs = tuple(combinations(range(n), 2))
    quadratic_columns = affine_columns + tuple(mul(coordinates[i], coordinates[j]) for i, j in pairs)
    image_monomials = (0,) + tuple(1 << i for i in range(n)) + tuple((1 << i) | (1 << j) for i, j in pairs)
    coefficients = _CoefficientBasis(quadratic_columns).solve(physical_phase)
    if coefficients is None:
        return None
    image_phase = frozenset(image_monomials[i] for i in bits(coefficients))
    certificate = FrameCertificate(blocks, image_phase, tuple(image_tests), changes)
    verify_frame_certificate(physical_phase, tests, certificate)
    return certificate


def recover_and_evaluate(blocks: Iterable[BlockFrame], physical_phase: Poly,
                         physical_tests: Iterable[Poly], *, kappa: Fraction = Fraction(1),
                         affine_changes: Iterable[AffineFrameChange] = ()) -> dict:
    """Recover the fixed-frame certificate and evaluate, or return no numerical answer."""
    tests = tuple(physical_tests)
    certificate = recover_image_chart(blocks, physical_phase, tests, affine_changes=affine_changes)
    if certificate is None:
        return {"status": "unresolved", "value": None, "reason": "outside_fixed_frame_gaussian_format",
                "gauss_calls": 0, "certificate": None}
    result = evaluate_network(physical_phase, tests, certificate, kappa=kappa)
    result["certificate"] = certificate
    return result


@dataclass(frozen=True)
class AffineTransition:
    """Image-block equation u_target = rows*u_source + shift; rank may be deficient."""
    source: int
    target: int
    rows: tuple[int, ...]
    shift: int = 0


def affine_transition_equations(blocks: Iterable[BlockFrame], transitions: Iterable[AffineTransition],
                                 *, extra: Iterable[Affine] = ()) -> tuple[Affine, ...]:
    """Compile affine block relations, including cycles, into one global system."""
    blocks = tuple(blocks)
    offsets = []
    n = 0
    for block in blocks:
        if not isinstance(block, BlockFrame) or not isinstance(block.m, int) or block.m < 1:
            raise ValueError("invalid block dimensions")
        offsets.append(n)
        n += block.m
    equations = list(extra)
    for q in equations:
        _test(q, n)
    for transition in transitions:
        if (not isinstance(transition, AffineTransition)
                or not 0 <= transition.source < len(blocks) or not 0 <= transition.target < len(blocks)):
            raise ValueError("transition endpoints are outside the block list")
        ns, nt = blocks[transition.source].m, blocks[transition.target].m
        if (len(transition.rows) != nt or any(not isinstance(row, int) or row < 0
                or row.bit_length() > ns for row in transition.rows)
                or not isinstance(transition.shift, int) or transition.shift < 0
                or transition.shift.bit_length() > nt):
            raise ValueError("invalid affine transition matrix or shift")
        for j, row in enumerate(transition.rows):
            mask = (row << offsets[transition.source]) ^ (1 << (offsets[transition.target] + j))
            equations.append(Affine(mask, transition.shift >> j & 1))
    return tuple(equations)


def compose_transitions(first: AffineTransition, second: AffineTransition,
                         blocks: Iterable[BlockFrame]) -> AffineTransition:
    """Compose two affine MAPS; eliminating a node also requires transporting its phase/tests."""
    blocks = tuple(blocks)
    affine_transition_equations(blocks, (first, second))
    if first.target != second.source:
        raise ValueError("affine transitions do not compose at a common block")
    rows = tuple(_xor_selected(first.rows, row) for row in second.rows)
    shift = sum((((row & first.shift).bit_count() & 1) ^ (second.shift >> i & 1)) << i
                for i, row in enumerate(second.rows))
    return AffineTransition(first.source, second.target, rows, shift)
