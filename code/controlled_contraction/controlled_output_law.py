#!/usr/bin/env python3
"""Quadratic history-fiber laws with a discovered rank-two constraint core.

Input coordinates are hidden bits k followed by endpoint bits z.  The explicit
cubic ANF f(k,z) may contain at most two hidden bits per monomial.  The squared
amplitude is 2**(-d-b) * (sum_k (-1)**f(k,z))**2.  Production code has no
hidden-space or additional endpoint-space enumeration: it enumerates only
the capped polarization pencil and core-complement Fourier characters.  If
the pencil has full endpoint rank, its single-point fibers incur the fully
charged endpoint enumeration cost.

The derived point-ticket count is 2**b*p(z), an integer.  Sampling is enabled
only after the exact total ticket count is checked to equal 2**b.  This checks
normalization of this nonnegative law, not the stronger history balance
identities.  No universal small-pencil/core-defect bound is asserted.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from random import Random
from typing import Iterable

from controlled_cubic import Affine, Poly, add, bits, gf2_rank, substitute
from controlled_constraints import (
    QuadraticConstraintChart, affine_images, find_rank_two_slice,
    independent_vectors, polarization_rows, validate_phase,
)
from controlled_gaussian_kernels import BoundaryKernel, GaussianChart, normalize_kernel
from controlled_layered import affine_solution
from controlled_residual import restrict_coordinates
from controlled_rerepresentation import (
    CoreResult, WorkCapExceeded, convert_near_rank_two, OpenConstraintChart,
)


class StructuralConditionFailed(ValueError):
    """The requested pencil/core regime failed; this is not a smallness claim."""


def _xor(values: Iterable[int]) -> int:
    result = 0
    for value in values:
        result ^= value
    return result


def _validate_equations(equations, n):
    result = tuple(equations)
    if any(not isinstance(eq, Affine) or not isinstance(eq.mask, int)
           or eq.mask < 0 or eq.mask.bit_length() > n or eq.const not in (0, 1)
           for eq in result):
        raise ValueError("invalid affine event")
    return result


def _pullback(equation: Affine, offset: int, columns: tuple[int, ...]) -> Affine:
    return Affine(sum(((equation.mask & v).bit_count() & 1) << j
                      for j, v in enumerate(columns)), equation.value(offset))


def _compose(offset, columns, inner_offset, inner_columns):
    origin = offset ^ _xor(columns[j] for j in bits(inner_offset))
    basis = tuple(_xor(columns[j] for j in bits(v)) for v in inner_columns)
    return origin, basis


@dataclass(frozen=True)
class AffineCell:
    ambient_bits: int
    offset: int
    columns: tuple[int, ...]

    @property
    def size(self) -> int:
        return 1 << len(self.columns)

    def point(self, index: int) -> int:
        if not isinstance(index, int) or not 0 <= index < self.size:
            raise ValueError("affine point index outside its register")
        return self.offset ^ _xor(self.columns[j] for j in bits(index))

    def intersect(self, equations=()) -> AffineCell | None:
        equations = _validate_equations(equations, self.ambient_bits)
        solution = affine_solution(tuple(_pullback(q, self.offset, self.columns)
                                         for q in equations), len(self.columns))
        if solution is None:
            return None
        origin, columns = _compose(self.offset, self.columns, solution[0], solution[1])
        return AffineCell(self.ambient_bits, origin, columns)


def decompose_rank_two(n: int, constraints: tuple[Poly, ...]) -> tuple[AffineCell, ...] | None:
    """Return <=4 disjoint affine solution cells, or reject the whole-span test.

    The input polynomials include all constants and affine parts.  The test is
    rank <=2 for EVERY polarization in their span, not only the listed rows.
    An empty tuple is certified inconsistency; None is structural rejection.
    """
    chart = QuadraticConstraintChart(n, frozenset(), tuple(constraints))
    chart.validate()
    found = find_rank_two_slice(chart)
    if found is None:
        return None
    rows = found[0]
    cells = []
    for label in range(1 << len(rows)):
        outer = affine_solution(tuple(Affine(row, (label >> i) & 1)
                                      for i, row in enumerate(rows)), n)
        if outer is None:
            raise ArithmeticError("independent selector has an empty fiber")
        offset, columns, _ = outer
        images = list(affine_images(n, columns, offset))
        tests = tuple(substitute(q, images) for q in constraints)
        if any(m.bit_count() > 1 for q in tests for m in q):
            raise ArithmeticError("recognized selector left a quadratic constraint")
        equations = tuple(Affine(_xor(m for m in q if m), int(0 in q)) for q in tests)
        inner = affine_solution(equations, len(columns))
        if inner is not None:
            origin, basis = _compose(offset, columns, inner[0], inner[1])
            cells.append(AffineCell(n, origin, basis))
    return tuple(cells)


def _test_basis(tests):
    """A full ANF row basis, with quadratic pivots before affine pivots."""
    pivots = {}
    for original in tests:
        row = original
        while row:
            pivot = max(row, key=lambda m: (m.bit_count(), m))
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row = add(row, pivots[pivot])
    return tuple(pivots.values())


def _affine_saturate(n, tests, offset, columns):
    """Impose affine combinations of tests while retaining original coordinates."""
    while True:
        tests = _test_basis(tests)
        affine = tuple(q for q in tests if all(m.bit_count() <= 1 for m in q))
        if not affine:
            return n, tests, offset, columns
        equations = tuple(Affine(_xor(m for m in q if m), int(0 in q)) for q in affine)
        solution = affine_solution(equations, n)
        if solution is None:
            return None
        point, basis, rank = solution
        if rank == 0:
            raise ArithmeticError("a nonzero affine test did not reduce dimension")
        images = list(affine_images(n, basis, point))
        tests = tuple(substitute(q, images) for q in tests)
        offset, columns = _compose(offset, columns, point, basis)
        n = len(basis)


@dataclass(frozen=True)
class WeightedAffineCell:
    cell: AffineCell
    point_tickets: int

    @property
    def tickets(self) -> int:
        return self.cell.size * self.point_tickets


@dataclass(frozen=True)
class PencilSlice:
    label: int
    rank: int
    offset: int
    columns: tuple[int, ...]
    core: CoreResult
    terms: tuple[BoundaryKernel, ...]
    planned_branches: int
    affine_cells: tuple[WeightedAffineCell, ...] | None


@dataclass(frozen=True)
class QuadraticFiberLaw:
    hidden_bits: int
    endpoint_bits: int
    phase: Poly
    pencil_rows: tuple[int, ...]
    slices: tuple[PencilSlice, ...]
    total_tickets: int
    charged_branches: int

    @property
    def normalized(self) -> bool:
        return self.total_tickets == (1 << self.endpoint_bits)

    @property
    def affine_cells(self) -> tuple[WeightedAffineCell, ...] | None:
        if any(s.affine_cells is None for s in self.slices):
            return None
        return tuple(cell for s in self.slices for cell in s.affine_cells)

    @property
    def gauss_calls_per_query(self) -> int:
        return sum(len(s.terms) for s in self.slices)

    @property
    def minimum_random_bits(self) -> int:
        """Exact worst-case fair-bit minimum for this endpoint law.

        Compilation removes zero-mass slices.  Every surviving slice has a
        point of probability 2**(d-r-b), so the largest surviving r determines
        the reduced common dyadic denominator and its necessity.
        """
        if not self.normalized:
            raise ValueError("a randomness budget requires a normalized law")
        return self.endpoint_bits - self.hidden_bits + max(s.rank for s in self.slices)

    def moment_numerator(self, parity: int = 0, equations=()) -> int:
        """2**b times a parity-weighted affine-event mass; no endpoint enumeration."""
        equations = _validate_equations(equations, self.endpoint_bits)
        if not isinstance(parity, int) or parity < 0 or parity.bit_length() > self.endpoint_bits:
            raise ValueError("invalid endpoint parity")
        total = Fraction(0)
        for s in self.slices:
            local_events = tuple(_pullback(q, s.offset, s.columns) for q in equations)
            local_parity = _pullback(Affine(parity), s.offset, s.columns).polynomial()
            for term in s.terms:
                chart = GaussianChart(len(s.columns), 0, add(term.phase, local_parity),
                                      term.support + local_events,
                                      term.kappa * (1 << (self.hidden_bits - s.rank)))
                kernel, _ = normalize_kernel(chart)
                total += kernel.value(0)
        if total.denominator != 1:
            raise ArithmeticError("quadratic-fiber ticket sum is not integral")
        return total.numerator

    def mass_numerator(self, equations=()) -> int:
        value = self.moment_numerator(equations=equations)
        if value < 0:
            raise ArithmeticError("a physical event acquired negative ticket mass")
        return value

    def mass(self, equations=()) -> Fraction:
        return Fraction(self.mass_numerator(equations), 1 << self.endpoint_bits)

    def parity_expectation(self, mask: int, equations=()) -> Fraction:
        """Unconditional expectation of parity times the event indicator."""
        return Fraction(self.moment_numerator(mask, equations), 1 << self.endpoint_bits)

    def _select_ticket(self, ticket: int, equations, total: int) -> int:
        if not isinstance(ticket, int) or not 0 <= ticket < total:
            raise ValueError("ticket outside the specified event")
        prefix = list(_validate_equations(equations, self.endpoint_bits))
        value = 0
        remaining = total
        for bit in range(self.endpoint_bits):
            zero = self.mass_numerator(tuple(prefix) + (Affine(1 << bit),))
            if not 0 <= zero <= remaining:
                raise ArithmeticError("prefix masses fail the probability partition")
            if ticket < zero:
                prefix.append(Affine(1 << bit))
                remaining = zero
            else:
                ticket -= zero
                value |= 1 << bit
                prefix.append(Affine(1 << bit, 1))
                remaining -= zero
        return value

    def sample_ticket(self, ticket: int) -> int:
        """One endpoint from a uniform b-bit ticket; bounded work for every ticket."""
        if not self.normalized:
            raise ValueError("sampling requires exact unit normalization")
        return self._select_ticket(ticket, (), 1 << self.endpoint_bits)

    def sample(self, rng: Random) -> int:
        """Use the exact minimal bounded fair-bit budget of the endpoint law."""
        return self.sample_minimal_ticket(rng.getrandbits(self.minimum_random_bits))

    def sample_minimal_ticket(self, ticket: int) -> int:
        width = self.minimum_random_bits
        if not isinstance(ticket, int) or not 0 <= ticket < (1 << width):
            raise ValueError("ticket outside the reduced dyadic denominator")
        return self.sample_ticket(ticket << (self.endpoint_bits - width))

    def sample_conditioned(self, equations, rng: Random) -> int:
        """Expected bounded work, with no inverse event-probability factor."""
        if not self.normalized:
            raise ValueError("sampling requires exact unit normalization")
        equations = _validate_equations(equations, self.endpoint_bits)
        total = self.mass_numerator(equations)
        if not total:
            raise ValueError("cannot condition on a zero-mass event")
        width = (total - 1).bit_length()
        while True:
            ticket = rng.getrandbits(width)
            if ticket < total:
                return self._select_ticket(ticket, equations, total)


def compile_fiber_law(hidden_bits: int, endpoint_bits: int, phase: Poly, *,
                      max_core_defect: int | None = None, max_pencil_slices: int = 4096,
                      max_core_search_work: int = 1_000_000,
                      max_branches: int = 16384,
                      require_normalized: bool = True) -> QuadraticFiberLaw:
    """Construct the law or explicitly reject a cap/structural/normalization test.

    The branch cap is GLOBAL over all pencil slices and includes planned zero
    branches. By default, search each slice in order of increasing defect with
    a shared work budget for that slice. An integer max_core_defect requests
    one feasibility test at that defect and may return a smaller core.  The full law is
    stored as signed Gaussian indicators; a positive <=4-cell decomposition is
    exposed only on slices with zero core defect.
    """
    if max_core_defect is not None and (not isinstance(max_core_defect, int) or max_core_defect < 0):
        raise ValueError("expected None or a nonnegative integer defect")
    for value in (hidden_bits, endpoint_bits, max_pencil_slices,
                  max_core_search_work, max_branches):
        if not isinstance(value, int) or value < 0:
            raise ValueError("dimensions and caps must be nonnegative integers")
    d, b = hidden_bits, endpoint_bits
    validate_phase(phase, d + b, 3)
    if not isinstance(phase, frozenset):
        raise ValueError("the phase must be an explicit frozenset ANF")
    hidden_mask = (1 << d) - 1
    if any((m & hidden_mask).bit_count() > 2 for m in phase):
        raise ValueError("the phase is not quadratic on hidden fibers")

    # Each hidden pair has an affine coefficient in endpoint variables.
    coefficients = {}
    for m in phase:
        hidden = m & hidden_mask
        if hidden.bit_count() == 2:
            endpoint = m >> d
            mask, constant = coefficients.get(hidden, (0, 0))
            if endpoint:
                mask ^= endpoint
            else:
                constant ^= 1
            coefficients[hidden] = mask, constant
    pencil_rows = independent_vectors(mask for mask, _ in coefficients.values())
    slice_count = 1 << len(pencil_rows)
    if slice_count > max_pencil_slices:
        raise WorkCapExceeded("polarization pencil exceeds its slice cap")

    phase_at_zero = restrict_coordinates(phase, d + b, tuple(range(d)), 0)
    slices = []
    charged = 0
    total = 0
    for label in range(slice_count):
        outer = affine_solution(tuple(Affine(row, (label >> i) & 1)
                                      for i, row in enumerate(pencil_rows)), b)
        if outer is None:
            raise ArithmeticError("independent pencil rows had an empty slice")
        offset, columns, _ = outer
        internal_phase = frozenset(pair for pair, (mask, constant) in coefficients.items()
                                   if ((mask & offset).bit_count() & 1) ^ constant)
        rows = polarization_rows(internal_phase, d)
        rank = gf2_rank(list(rows))
        radical = affine_solution(tuple(Affine(row) for row in rows), d)[1]
        tests = tuple(add(restrict_coordinates(phase, d + b, tuple(range(d)), direction),
                          phase_at_zero) for direction in radical)
        images = list(affine_images(b, columns, offset))
        tests = tuple(substitute(q, images) for q in tests)
        reduced = _affine_saturate(len(columns), tests, offset, columns)
        if reduced is None:
            continue
        n, tests, offset, columns = reduced
        core, conversion = convert_near_rank_two(
            OpenConstraintChart(0, n, frozenset(), tests), max_core_defect,
            max_search_work=max_core_search_work, max_branches=max_branches - charged)
        if not core.found:
            raise StructuralConditionFailed(f"slice {label} has no rank-two core within the defect cap")
        if conversion is None:
            raise ArithmeticError("successful core discovery omitted its conversion")
        charged += conversion.planned_branches
        cells = None
        if core.actual_defect == 0:
            local_cells = decompose_rank_two(n, tests)
            if local_cells is None:
                raise ArithmeticError("zero-defect core failed whole-span recognition")
            mapped = []
            for cell in local_cells:
                point, basis = _compose(offset, columns, cell.offset, cell.columns)
                mapped.append(WeightedAffineCell(AffineCell(b, point, basis), 1 << (d - rank)))
            cells = tuple(mapped)
        record = PencilSlice(label, rank, offset, columns, core, conversion.terms,
                             conversion.planned_branches, cells)
        # The represented indicator is nonnegative even if its Gaussian
        # expansion is signed.  Zero total mass therefore certifies an empty
        # feasible slice, and it must not inflate the randomness rank r_*.
        one_slice = QuadraticFiberLaw(d, b, phase, pencil_rows, (record,), 0, charged)
        mass = one_slice.mass_numerator()
        if mass:
            slices.append(record)
            total += mass
    result = QuadraticFiberLaw(d, b, phase, pencil_rows, tuple(slices), total, charged)
    if require_normalized and not result.normalized:
        raise ValueError(f"fiber law has {total} tickets; expected {1 << b}")
    return result
