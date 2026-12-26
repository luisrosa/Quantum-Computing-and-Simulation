#!/usr/bin/env python3
"""Verified affine cancellation of normalized Boolean histories (M1).

All phase manipulations use squarefree ANF and binary Gaussian elimination.
A supplied affine certificate is verified without enumerating histories;
its fixed-space phase is also checked to descend along the image of M.
This extra check establishes the amplitude identity even on abstract input
whose balance has not been certified. Balance inheritance requires balanced
input, supplied by circuit extraction or another proved construction.

The mathematical theorem holds at any fixed phase degree. This reference
implementation deliberately accepts degree at most three. Exponential work
is confined to the declared terminal displacement enumeration and small
independent tests. A limited syntactic block finder is included; it is not
a universal search for affine cancellation maps.

Vectors, matrix rows and ANF monomials are nonnegative integer bit masks;
bit i is coordinate i. A monomial mask 0 is the constant one. Arithmetic
in the Boolean ring is exact, and parity readout uses fractions.Fraction.
The implementation uses only the standard library.
"""
from __future__ import annotations

import argparse
import json
import secrets
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations
from typing import Callable, Iterable, Iterator, Sequence

def parity(value: int) -> int:
    return value.bit_count() & 1


def _check_mask(value: int, n: int) -> None:
    if not isinstance(value, int) or not 0 <= value < (1 << n):
        raise ValueError(f"mask {value!r} is outside F_2^{n}")


def _bits(mask: int) -> Iterator[int]:
    """Yield the one-bit masks present in mask, in increasing order."""
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _xor_terms(terms: Iterable[int]) -> frozenset[int]:
    answer: set[int] = set()
    for term in terms:
        if term in answer:
            answer.remove(term)
        else:
            answer.add(term)
    return frozenset(answer)


def _multiply_terms(left: Iterable[int], right: Iterable[int]) -> frozenset[int]:
    """Multiply in the Boolean ring: x_i**2=x_i, coefficients in F_2."""
    right_terms = tuple(right)
    return _xor_terms(a | b for a in left for b in right_terms)


@dataclass(frozen=True)
class BooleanPolynomial:
    n: int
    monomials: frozenset[int]

    def __init__(self, n: int, monomials: Iterable[int] = ()) -> None:
        if not isinstance(n, int) or n < 0:
            raise ValueError("the number of variables must be nonnegative")
        terms = list(monomials)
        for term in terms:
            _check_mask(term, n)
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "monomials", _xor_terms(terms))

    @property
    def degree(self) -> int:
        """ANF degree, with -1 as the implementation sentinel for zero.

        The manuscript assigns degree zero to the zero polynomial. Both
        conventions accept the same polynomials in every degree-at-most-D
        interface here; -1 distinguishes an empty ANF from a constant one.
        """
        return max((term.bit_count() for term in self.monomials), default=-1)

    def evaluate(self, point: int) -> int:
        _check_mask(point, self.n)
        return sum((point & term) == term for term in self.monomials) & 1

    __call__ = evaluate

    def __xor__(self, other: BooleanPolynomial) -> BooleanPolynomial:
        if self.n != other.n:
            raise ValueError("polynomial ambient dimensions differ")
        return BooleanPolynomial(self.n, self.monomials ^ other.monomials)

    def substitute_affine(
        self, origin: int, basis: Sequence[int]
    ) -> BooleanPolynomial:
        """Pull back along z -> origin + sum_j z_j*basis[j].

        The columns need not be independent.  The output has len(basis)
        variables.  For fixed input degree this uses polynomial work.
        """
        _check_mask(origin, self.n)
        columns = tuple(basis)
        for column in columns:
            _check_mask(column, self.n)
        forms: list[frozenset[int]] = []
        for i in range(self.n):
            terms = [0] if (origin >> i) & 1 else []
            terms.extend(1 << j for j, column in enumerate(columns) if (column >> i) & 1)
            forms.append(frozenset(terms))
        output: set[int] = set()
        for monomial in self.monomials:
            product: frozenset[int] = frozenset((0,))
            for bit in _bits(monomial):
                product = _multiply_terms(product, forms[bit.bit_length() - 1])
            output.symmetric_difference_update(product)
        return BooleanPolynomial(len(columns), output)

    def derivative(self, direction: int) -> BooleanPolynomial:
        translated = self.substitute_affine(direction, tuple(1 << i for i in range(self.n)))
        return self ^ translated


def canonical_basis(n: int, vectors: Iterable[int]) -> tuple[int, ...]:
    """Unique reduced row basis, with decreasing pivot positions."""
    rows: dict[int, int] = {}
    for vector in vectors:
        _check_mask(vector, n)
        for pivot in sorted(rows, reverse=True):
            if (vector >> pivot) & 1:
                vector ^= rows[pivot]
        if not vector:
            continue
        pivot = vector.bit_length() - 1
        for old_pivot in list(rows):
            if (rows[old_pivot] >> pivot) & 1:
                rows[old_pivot] ^= vector
        rows[pivot] = vector
    return tuple(rows[pivot] for pivot in sorted(rows, reverse=True))


def _reduce(vector: int, basis: Sequence[int]) -> int:
    for row in basis:
        if (vector >> (row.bit_length() - 1)) & 1:
            vector ^= row
    return vector


@dataclass(frozen=True)
class AffineSpace:
    n: int
    origin: int
    basis: tuple[int, ...]

    def __init__(self, n: int, origin: int = 0, basis: Iterable[int] = ()) -> None:
        if not isinstance(n, int) or n < 0:
            raise ValueError("the ambient dimension must be nonnegative")
        _check_mask(origin, n)
        reduced = canonical_basis(n, basis)
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "origin", _reduce(origin, reduced))
        object.__setattr__(self, "basis", reduced)

    @property
    def dimension(self) -> int:
        return len(self.basis)

    def linear_image(self, coefficients: int) -> int:
        _check_mask(coefficients, self.dimension)
        answer = 0
        for j, vector in enumerate(self.basis):
            if (coefficients >> j) & 1:
                answer ^= vector
        return answer

    def point(self, coefficients: int) -> int:
        return self.origin ^ self.linear_image(coefficients)

    def contains(self, point: int) -> bool:
        _check_mask(point, self.n)
        return _reduce(point ^ self.origin, self.basis) == 0

    def points(self) -> Iterator[int]:
        """Explicit enumeration; intended for quotient loops and small tests."""
        for coefficients in range(1 << self.dimension):
            yield self.point(coefficients)


def _rref_constraints(
    n: int, equations: Iterable[tuple[int, int]]
) -> tuple[tuple[int, int], ...] | None:
    rows: dict[int, tuple[int, int]] = {}
    for mask, rhs in equations:
        _check_mask(mask, n)
        if rhs not in (0, 1):
            raise ValueError("a binary equation must have right-hand side 0 or 1")
        for pivot in sorted(rows, reverse=True):
            if (mask >> pivot) & 1:
                row_mask, row_rhs = rows[pivot]
                mask ^= row_mask
                rhs ^= row_rhs
        if not mask:
            if rhs:
                return None
            continue
        pivot = mask.bit_length() - 1
        for old_pivot, (old_mask, old_rhs) in list(rows.items()):
            if (old_mask >> pivot) & 1:
                rows[old_pivot] = (old_mask ^ mask, old_rhs ^ rhs)
        rows[pivot] = (mask, rhs)
    return tuple(rows[pivot] for pivot in sorted(rows, reverse=True))


def solve_affine(n: int, equations: Iterable[tuple[int, int]]) -> AffineSpace | None:
    """Solve parity(mask & x)=rhs by binary Gaussian elimination."""
    rows = _rref_constraints(n, equations)
    if rows is None:
        return None
    pivots = {mask.bit_length() - 1 for mask, _ in rows}
    origin = sum(rhs << (mask.bit_length() - 1) for mask, rhs in rows)
    basis: list[int] = []
    for free in range(n):
        if free in pivots:
            continue
        vector = 1 << free
        for mask, _ in rows:
            if (mask >> free) & 1:
                vector |= 1 << (mask.bit_length() - 1)
        basis.append(vector)
    return AffineSpace(n, origin, basis)


def _compose_affine(outer: AffineSpace, inner: AffineSpace) -> AffineSpace:
    if inner.n != outer.dimension:
        raise ValueError("affine composition dimensions differ")
    return AffineSpace(
        outer.n,
        outer.point(inner.origin),
        (outer.linear_image(vector) for vector in inner.basis),
    )


def _restrict_equations(
    space: AffineSpace, equations: Iterable[tuple[int, int]]
) -> list[tuple[int, int]]:
    answer = []
    for mask, rhs in equations:
        _check_mask(mask, space.n)
        local_mask = sum(parity(mask & vector) << j for j, vector in enumerate(space.basis))
        answer.append((local_mask, rhs ^ parity(mask & space.origin)))
    return answer


def intersect_equations(
    space: AffineSpace, equations: Iterable[tuple[int, int]]
) -> AffineSpace | None:
    local = solve_affine(space.dimension, _restrict_equations(space, equations))
    return None if local is None else _compose_affine(space, local)


def affine_equations(space: AffineSpace) -> tuple[tuple[int, int], ...]:
    normals = solve_affine(space.n, ((vector, 0) for vector in space.basis))
    assert normals is not None
    return tuple((normal, parity(normal & space.origin)) for normal in normals.basis)


def quadratic_gauss_sum(polynomial: BooleanPolynomial) -> int:
    """Return sum_x (-1)**polynomial(x), using polynomial-time elimination.

    A pair xy+x*a(z)+y*b(z)+c(z) sums to 2*(-1)**(c(z)+a(z)*b(z)).
    Here a and b are affine, so each elimination remains quadratic.
    """
    if polynomial.degree > 2:
        raise ValueError("quadratic_gauss_sum requires degree at most two")
    terms = set(polynomial.monomials)
    remaining_variables = polynomial.n
    multiplier = 1
    while True:
        pair = next((term for term in sorted(terms) if term.bit_count() == 2), None)
        if pair is None:
            if any(term for term in terms):
                return 0
            sign = -1 if 0 in terms else 1
            return sign * multiplier * (1 << remaining_variables)
        x = pair & -pair
        y = pair ^ x
        a = {term ^ x for term in terms if term & x and not term & y}
        b = {term ^ y for term in terms if term & y and not term & x}
        c = {term for term in terms if not term & pair}
        terms = c ^ set(_multiply_terms(a, b))
        remaining_variables -= 2
        multiplier *= 2


def quadratic_polarization_rows(polynomial: BooleanPolynomial) -> tuple[int, ...]:
    if polynomial.degree > 2:
        raise ValueError("polarization requires a quadratic polynomial")
    rows = [0] * polynomial.n
    for term in polynomial.monomials:
        if term.bit_count() == 2:
            x = term & -term
            y = term ^ x
            rows[x.bit_length() - 1] ^= y
            rows[y.bit_length() - 1] ^= x
    return tuple(rows)


def quadratic_zero_witness(polynomial: BooleanPolynomial) -> int | None:
    """Return a radical translation reversing the phase, or None if none exists."""
    rows = quadratic_polarization_rows(polynomial)
    radical = solve_affine(polynomial.n, ((row, 0) for row in rows))
    assert radical is not None
    constant = polynomial.evaluate(0)
    for vector in radical.basis:
        if polynomial.evaluate(vector) ^ constant:
            return vector
    return None


def cubic_contraction_rows(polynomial: BooleanPolynomial, direction: int) -> tuple[int, ...]:
    """Rows of B(direction), the contracted cubic polarization."""
    if polynomial.degree > 3:
        raise ValueError("the history phase must have degree at most three")
    _check_mask(direction, polynomial.n)
    rows = [0] * polynomial.n
    for term in polynomial.monomials:
        if term.bit_count() != 3:
            continue
        bits = tuple(_bits(term))
        for contracted in bits:
            if not direction & contracted:
                continue
            pair = term ^ contracted
            x = pair & -pair
            y = pair ^ x
            rows[x.bit_length() - 1] ^= y
            rows[y.bit_length() - 1] ^= x
    return tuple(rows)


def _cubic_radical_equations(polynomial: BooleanPolynomial) -> tuple[tuple[int, int], ...]:
    if polynomial.degree > 3:
        raise ValueError("the history phase must have degree at most three")
    pair_coefficients: dict[int, int] = {}
    for term in polynomial.monomials:
        if term.bit_count() == 3:
            for bit in _bits(term):
                pair = term ^ bit
                pair_coefficients[pair] = pair_coefficients.get(pair, 0) ^ bit
    return tuple((row, 0) for _, row in sorted(pair_coefficients.items()) if row)


def common_cubic_radical(polynomial: BooleanPolynomial) -> AffineSpace:
    answer = solve_affine(polynomial.n, _cubic_radical_equations(polynomial))
    assert answer is not None
    return answer


def _validate_problem(polynomial: BooleanPolynomial, kernel: AffineSpace, ell: int) -> None:
    if polynomial.degree > 3:
        raise ValueError("the history phase must have degree at most three")
    if kernel.n != polynomial.n:
        raise ValueError("phase and displacement ambient dimensions differ")
    if kernel.origin:
        raise ValueError("K must be a linear space, not a nontrivial affine coset")
    _check_mask(ell, polynomial.n)


def _matrix_vector(rows: Sequence[int], vector: int) -> int:
    return sum(parity(row & vector) << i for i, row in enumerate(rows))


def _compose_matrix_row(row: int, matrix_rows: Sequence[int]) -> int:
    answer = 0
    for bit in _bits(row):
        answer ^= matrix_rows[bit.bit_length() - 1]
    return answer


@dataclass(frozen=True)
class AffineCancellationReduction:
    """An exact quotient of the fixed space by the involution's image.

    ``phase`` and the returned endpoint map use the reduced history
    coordinates.  ``lift_history(z,a)`` parametrizes every original
    surviving history exactly once as z and the image coordinates a
    vary.  The omitted nonfixed histories cancel in endpoint fibers.
    """

    phase: BooleanPolynomial
    endpoint_rows: tuple[int, ...]
    endpoint_offset: int
    fixed_origin: int
    quotient_basis: tuple[int, ...]
    image_basis: tuple[int, ...]
    rank: int
    original_history_dimension: int
    original_kernel_dimension: int
    reduced_kernel_dimension: int
    rank_on_kernel: int

    def lift_history(self, coordinates: int, fiber_coordinates: int = 0) -> int:
        _check_mask(coordinates, len(self.quotient_basis))
        _check_mask(fiber_coordinates, len(self.image_basis))
        result = self.fixed_origin
        for j, vector in enumerate(self.quotient_basis):
            if (coordinates >> j) & 1:
                result ^= vector
        for j, vector in enumerate(self.image_basis):
            if (fiber_coordinates >> j) & 1:
                result ^= vector
        return result


def apply_affine_cancellation(
    polynomial: BooleanPolynomial,
    endpoint_rows: Sequence[int],
    endpoint_offset: int,
    matrix_rows: Sequence[int],
    beta: int,
) -> AffineCancellationReduction:
    """Verify and apply a supplied affine cancellation certificate.

    The proposed map is tau(u)=u+M*u+beta.  All checks use polynomial
    algebra or binary linear algebra, without enumerating histories:

    * M**2=0, M*beta=0, A*M=0, and A*beta=0;
    * for every coordinate h_i of h(u)=M*u+beta, the Boolean polynomial
      h_i(u)*(f(tau(u))+f(u)+1) vanishes identically;
    * Fix(tau) is nonempty;
    * the restricted phase on Fix(tau) is invariant under im(M).

    For a balanced history pair, the last property follows from the
    norm-saturation theorem.  This implementation checks it directly
    instead of testing balance, which can require exponentially many
    correlations.  Therefore the returned normalized endpoint-amplitude
    identity holds for any input passing all checks, balanced or not.

    If r=rank(M), the returned phase has n-2*r variables.  Summing over
    the r image coordinates contributes 2**r, exactly compensating the
    changed factor 2**(-n/2).  Rank-zero certificates are allowed but
    give no dimension progress.  Invalid certificates raise ValueError.
    """
    n = polynomial.n
    if polynomial.degree > 3:
        raise ValueError("affine cancellation currently requires a cubic phase")
    endpoints = tuple(endpoint_rows)
    matrix = tuple(matrix_rows)
    if len(matrix) != n:
        raise ValueError("M must have exactly n rows")
    for row in endpoints + matrix:
        _check_mask(row, n)
    _check_mask(endpoint_offset, len(endpoints))
    _check_mask(beta, n)
    if any(_compose_matrix_row(row, matrix) for row in matrix):
        raise ValueError("the proposed affine map fails M**2=0")
    if _matrix_vector(matrix, beta):
        raise ValueError("the proposed affine map fails M*beta=0")
    if any(_compose_matrix_row(row, matrix) for row in endpoints):
        raise ValueError("the proposed cancellation does not preserve endpoints: A*M != 0")
    if _matrix_vector(endpoints, beta):
        raise ValueError("the proposed cancellation does not preserve endpoints: A*beta != 0")

    fixed = solve_affine(n, ((row, (beta >> i) & 1) for i, row in enumerate(matrix)))
    if fixed is None:
        raise ValueError("the supplied involution has no fixed histories")
    image = canonical_basis(n, (_matrix_vector(matrix, 1 << i) for i in range(n)))
    rank = len(image)

    tau_columns = tuple((1 << i) ^ _matrix_vector(matrix, 1 << i) for i in range(n))
    defect = (
        polynomial.substitute_affine(beta, tau_columns)
        ^ polynomial
        ^ BooleanPolynomial(n, (0,))
    )
    for i, row in enumerate(matrix):
        h_terms = list(_bits(row))
        if (beta >> i) & 1:
            h_terms.append(0)
        if _multiply_terms(h_terms, defect.monomials):
            raise ValueError("the affine map does not reverse phase on all nonfixed histories")

    # Extend im(M) to ker(M).  Nilpotence makes the containment exact.
    running = image
    quotient_basis: list[int] = []
    for vector in fixed.basis:
        if _reduce(vector, running):
            quotient_basis.append(vector)
            running = canonical_basis(n, running + (vector,))
    if len(quotient_basis) != n - 2 * rank:
        raise AssertionError("the affine involution produced inconsistent quotient dimensions")

    fixed_phase = polynomial.substitute_affine(fixed.origin, image + tuple(quotient_basis))
    image_coordinate_mask = (1 << rank) - 1
    if any(term & image_coordinate_mask for term in fixed_phase.monomials):
        raise ValueError(
            "the fixed-space phase does not descend along im(M); "
            "the balanced-input consequence is not satisfied"
        )
    reduced_phase = BooleanPolynomial(
        n - 2 * rank, (term >> rank for term in fixed_phase.monomials)
    )
    reduced_rows = tuple(
        sum(parity(row & vector) << j for j, vector in enumerate(quotient_basis))
        for row in endpoints
    )
    reduced_offset = endpoint_offset ^ _matrix_vector(endpoints, fixed.origin)
    original_kernel = solve_affine(n, ((row, 0) for row in endpoints))
    reduced_kernel = solve_affine(reduced_phase.n, ((row, 0) for row in reduced_rows))
    assert original_kernel is not None and reduced_kernel is not None
    rank_on_kernel = len(
        canonical_basis(n, (_matrix_vector(matrix, vector) for vector in original_kernel.basis))
    )
    if reduced_kernel.dimension != original_kernel.dimension - rank - rank_on_kernel:
        raise AssertionError("the reduced displacement dimension identity failed")
    return AffineCancellationReduction(
        phase=reduced_phase,
        endpoint_rows=reduced_rows,
        endpoint_offset=reduced_offset,
        fixed_origin=fixed.origin,
        quotient_basis=tuple(quotient_basis),
        image_basis=image,
        rank=rank,
        original_history_dimension=n,
        original_kernel_dimension=original_kernel.dimension,
        reduced_kernel_dimension=reduced_kernel.dimension,
        rank_on_kernel=rank_on_kernel,
    )


class WorkLimitExceeded(RuntimeError):
    pass


def _complement_basis(n: int, subspace_basis: Sequence[int]) -> tuple[int, ...]:
    running = canonical_basis(n, subspace_basis)
    complement: list[int] = []
    for i in range(n):
        unit = 1 << i
        if _reduce(unit, running):
            complement.append(unit)
            running = canonical_basis(n, running + (unit,))
    return tuple(complement)


@dataclass(frozen=True)
class History:
    """Cubic phase with affine endpoints pi(u)=endpoint_offset+A*u.

    ``endpoint_rows`` contains one n-bit row per output bit; redundant
    and zero rows are permitted. The model does not assert balance from
    an arbitrary coefficient list. Circuit extraction below proves it,
    and a valid balanced reduction inherits it.
    """

    phase: BooleanPolynomial
    endpoint_rows: tuple[int, ...]
    endpoint_offset: int = 0

    def __post_init__(self) -> None:
        if self.phase.degree > 3:
            raise ValueError("History currently requires degree at most three")
        object.__setattr__(self, "endpoint_rows", tuple(self.endpoint_rows))
        for row in self.endpoint_rows:
            _check_mask(row, self.phase.n)
        _check_mask(self.endpoint_offset, len(self.endpoint_rows))

    @property
    def kernel(self) -> AffineSpace:
        answer = solve_affine(self.phase.n, ((row, 0) for row in self.endpoint_rows))
        assert answer is not None
        return answer

    def endpoint(self, history: int) -> int:
        _check_mask(history, self.phase.n)
        return self.endpoint_offset ^ _matrix_vector(self.endpoint_rows, history)

    def parity_pullback(self, output_mask: int) -> tuple[int, int]:
        """Return (ell,c) for the pulled-back parity c+ell(u)."""
        _check_mask(output_mask, len(self.endpoint_rows))
        return (_compose_matrix_row(output_mask, self.endpoint_rows),
                parity(output_mask & self.endpoint_offset))


@dataclass(frozen=True)
class AffineCertificate:
    matrix_rows: tuple[int, ...]
    beta: int = 0


@dataclass(frozen=True)
class SequenceReduction:
    history: History
    reductions: tuple[AffineCancellationReduction, ...]
    certificates: tuple[AffineCertificate, ...]


def apply_sequence(
    history: History, certificates: Iterable[AffineCertificate]
) -> SequenceReduction:
    """Apply a supplied productive sequence, rejecting rank-zero moves.

    A certificate at step j uses the coordinates produced at step j-1.
    Output coordinates remain fixed; the affine output offset transports
    every target sign without a separately guessed parity convention.
    """
    current = history
    reductions = []
    used = []
    for certificate in certificates:
        reduction = apply_affine_cancellation(
            current.phase, current.endpoint_rows, current.endpoint_offset,
            certificate.matrix_rows, certificate.beta,
        )
        if reduction.rank == 0:
            raise ValueError("a productive cancellation sequence cannot contain rank-zero moves")
        current = History(reduction.phase, reduction.endpoint_rows, reduction.endpoint_offset)
        reductions.append(reduction)
        used.append(certificate)
    return SequenceReduction(current, tuple(reductions), tuple(used))


def find_rank_one_certificate(history: History) -> AffineCertificate | None:
    """Find a rank-one move by K intersect common_cubic_radical.

    Complete for balanced cubic inputs by Proposition prop:rankone.
    The returned certificate is also valid whenever the displayed ANF
    checks succeed on an abstract input. This is not rank-two/three search.
    """
    directions = intersect_equations(history.kernel, _cubic_radical_equations(history.phase))
    assert directions is not None and directions.origin == 0
    for direction in directions.basis:
        derivative = history.phase.derivative(direction)
        if derivative.degree > 1:
            raise AssertionError("a cubic-radical derivative should be affine")
        linear = sum(term for term in derivative.monomials if term)
        if not linear:
            continue
        beta = direction if 0 in derivative.monomials else 0
        rows = tuple(linear if (direction >> i) & 1 else 0
                     for i in range(history.phase.n))
        return AffineCertificate(rows, beta)
    return None


@dataclass(frozen=True)
class MixedDifferenceTest:
    """Successive separating directions or a subspace witnessing failure."""

    witnesses: tuple[int, ...]
    obstruction: AffineSpace | None

    @property
    def passed(self) -> bool:
        return self.obstruction is None


def mixed_difference_test(history: History) -> MixedDifferenceTest:
    """Decide Appendix E's simultaneous condition without listing subspaces.

    A successful row on U cuts U down by one dimension. For every nonzero
    L in the initial kernel, the first row that cuts L gives its witness.
    A failed test is compatible with balance.
    """
    f = history.phase
    if f.degree > 3:
        raise ValueError("the mixed-difference test requires degree at most three")
    current = history.kernel
    witnesses = []
    while current.dimension:
        directions = solve_affine(f.n, (
            (row, 0) for v in current.basis for row in cubic_contraction_rows(f, v) if row
        ))
        assert directions is not None
        for e in directions.basis:
            # Bilinear on directions x current. Evaluate the constant at x=0.
            alpha = sum((f(e ^ v) ^ f(e) ^ f(v) ^ f(0)) << i
                        for i, v in enumerate(current.basis))
            if alpha:
                break
        else:
            return MixedDifferenceTest(tuple(witnesses), current)
        witnesses.append(e)
        remaining = solve_affine(current.dimension, [(alpha, 0)])
        assert remaining is not None
        current = AffineSpace(f.n, 0, (current.linear_image(b) for b in remaining.basis))
    return MixedDifferenceTest(tuple(witnesses), None)


def _first_factor(
    f: BooleanPolynomial, certificate: AffineCertificate,
    witnesses: tuple[int, ...], rank: int,
) -> AffineCertificate:
    """Project the displacement on the original space down to a single line."""
    n = f.n
    columns = tuple(_matrix_vector(certificate.matrix_rows, 1 << i) for i in range(n))
    beta = certificate.beta
    while rank > 1:
        # Before the first row that cuts the current image, every preceding
        # row vanishes on it. Thus this row is linear on the entire image.
        for e in witnesses:
            def alpha(v: int) -> int:
                return f(e ^ v) ^ f(e) ^ f(v) ^ f(0)
            if any(alpha(v) for v in columns):
                break
        else:
            raise AssertionError("a nonzero displacement image has no witness")
        u = 0
        for bit in _bits(e):
            u ^= columns[bit.bit_length() - 1]
        if alpha(u) != 1:
            raise AssertionError("the witness fails the displacement pivot identity")
        columns = tuple(v ^ u if alpha(v) else v for v in columns)
        if alpha(beta):
            beta ^= u
        rank -= 1
    rows = tuple(sum(((v >> i) & 1) << j for j, v in enumerate(columns)) for i in range(n))
    return AffineCertificate(rows, beta)


def _descend_certificate(
    certificate: AffineCertificate, step: AffineCancellationReduction,
) -> AffineCertificate:
    """Transport the remaining displacement through this fixed-set quotient."""
    # Write the chosen section as x = o + Qz. A dual row of Q vanishing
    # on the removed image reads off one coordinate of the surviving shift.
    vectors = step.image_basis + step.quotient_basis
    rows = []
    beta = 0
    at_origin = certificate.beta ^ _matrix_vector(certificate.matrix_rows, step.fixed_origin)
    for i, v in enumerate(step.quotient_basis):
        dual = solve_affine(step.original_history_dimension, ((w, int(w == v)) for w in vectors))
        assert dual is not None
        row = _compose_matrix_row(dual.origin, certificate.matrix_rows)
        rows.append(sum(parity(row & w) << j for j, w in enumerate(step.quotient_basis)))
        beta |= parity(dual.origin & at_origin) << i
    return AffineCertificate(tuple(rows), beta)


def factor_affine_certificate(history: History, certificate: AffineCertificate) -> SequenceReduction:
    """Factor a specified productive move into rank-one certificates (Appendix E).

    Returns the successive quotient charts chosen by apply_sequence, which
    need not use the direct quotient's coordinates. Reversing the list of
    lift_history calls recovers the same surviving cosets as the direct step.
    Requires the simultaneous mixed-difference condition. No history or
    subspace enumeration is used.
    """
    current = history
    remaining = certificate
    rank = apply_sequence(current, [remaining]).reductions[0].rank
    reductions = []
    certificates = []
    while rank:
        test = mixed_difference_test(current)
        if not test.passed:
            raise ValueError("the simultaneous mixed-difference condition failed")
        move = _first_factor(current.phase, remaining, test.witnesses, rank)
        step = apply_sequence(current, [move])
        reduction = step.reductions[0]
        if reduction.rank != 1:
            raise AssertionError("projected move must have rank one")
        certificates.append(move)
        reductions.append(reduction)
        current = step.history
        rank -= 1
        if rank:
            remaining = _descend_certificate(remaining, reduction)
            if apply_sequence(current, [remaining]).reductions[0].rank != rank:
                raise AssertionError("residual displacement has unexpected rank")
    return SequenceReduction(current, tuple(reductions), tuple(certificates))


def reduce_chronological(history: History) -> SequenceReduction:
    """Obtain a terminal representative on the domain certified in Appendix E.

    The test also admits abstract presentations. A terminal representative
    may have nonzero hidden dimension. The certificates replay via apply_sequence.
    """
    if not mixed_difference_test(history).passed:
        raise ValueError("the simultaneous mixed-difference condition failed")
    current = history
    reductions = []
    certificates = []
    while (move := find_rank_one_certificate(current)) is not None:
        step = apply_sequence(current, [move])
        reductions.extend(step.reductions)
        certificates.append(move)
        current = step.history
    return SequenceReduction(current, tuple(reductions), tuple(certificates))


def evaluate_terminal_parity(
    history: History, output_mask: int, *, max_sectors: int | None = 1_000_000
) -> Fraction:
    """Exact output-parity expectation in 2**dim(K) quadratic Gauss calls.

    ``max_sectors`` is checked before enumeration. Exceeding it raises
    WorkLimitExceeded and returns no numerical answer. The normalization
    is 2**(-t), with no extra average over K. The affine endpoint sign is
    included. No assumption of balance is used to simplify the sum.
    """
    if max_sectors is not None and (not isinstance(max_sectors, int) or max_sectors < 0):
        raise ValueError("max_sectors must be a nonnegative integer or None")
    kernel = history.kernel
    count = 1 << kernel.dimension
    if max_sectors is not None and count > max_sectors:
        raise WorkLimitExceeded(f"terminal readout needs {count} sectors, exceeding cap {max_sectors}")
    ell, constant = history.parity_pullback(output_mask)
    linear_phase = BooleanPolynomial(history.phase.n, tuple(_bits(ell)))
    numerator = sum(quadratic_gauss_sum(history.phase.derivative(h) ^ linear_phase)
                    for h in kernel.points())
    return Fraction((-1 if constant else 1) * numerator, 1 << history.phase.n)


def _mass_on_affine_space(
    history: History, space: AffineSpace | None, kernel: AffineSpace,
) -> int:
    """Sum the two-copy numerator on a union of complete endpoint fibers."""
    if space is None:
        return 0
    return sum(
        quadratic_gauss_sum(history.phase.derivative(h).substitute_affine(
            space.origin, space.basis))
        for h in kernel.points()
    )


def endpoint_mass_numerator(
    history: History, conditions: Iterable[tuple[int, int]] = (), *,
    max_sectors: int | None = 1_000_000,
) -> int:
    """Exact mass of affine endpoint conditions, multiplied by 2**t.

    A pair (mask, rhs) constrains parity(mask & endpoint) == rhs. Prefix
    conditions are (1 << j, bit_j). Redundant and inconsistent conditions
    are allowed; an inconsistent system has mass zero. Each nonempty
    query uses exactly 2**dim(K) quadratic Gauss calls and includes the
    affine endpoint offset. The result is a nonnegative integer, whether
    or not the input presentation is normalized. Dividing by 2**t gives
    its squared-amplitude mass; normalization is a separate property.
    """
    if max_sectors is not None and (not isinstance(max_sectors, int) or max_sectors < 0):
        raise ValueError("max_sectors must be a nonnegative integer or None")
    equations = []
    for mask, rhs in conditions:
        if rhs not in (0, 1):
            raise ValueError("an endpoint condition must have right-hand side 0 or 1")
        row, offset = history.parity_pullback(mask)
        equations.append((row, rhs ^ offset))
    space = solve_affine(history.phase.n, equations)
    if space is None:
        return 0
    kernel = history.kernel
    count = 1 << kernel.dimension
    if max_sectors is not None and count > max_sectors:
        raise WorkLimitExceeded(f"endpoint mass needs {count} sectors, exceeding cap {max_sectors}")
    return _mass_on_affine_space(history, space, kernel)


def sample_terminal_endpoint(
    history: History, *, draw_bits: Callable[[int], int] | None = None,
    max_gauss_calls: int | None = 1_000_000,
) -> int:
    """Sample the exact endpoint law using a single t-bit random integer.

    Requires a normalized cubic presentation. Normalization is checked
    by the exact full mass; this does not assert the stronger balance
    property. If draw_bits(t) is uniform on range(2**t), the returned law
    is exactly the squared-amplitude endpoint law. The default source is
    secrets.randbits. At t=0 no random-source call is made.

    Independent rows of the endpoint map give b=rank(A) decisions. The
    total Gauss-call bound, including the normalization check, is
    (b+1)*2**dim(K). It is checked before displacement enumeration and
    before requesting randomness. No rejection loop or floating-point
    probabilities are used. Redundant endpoint bits are reconstructed
    by binary elimination after the b decisions.
    """
    if max_gauss_calls is not None and (
        not isinstance(max_gauss_calls, int) or max_gauss_calls < 0
    ):
        raise ValueError("max_gauss_calls must be a nonnegative integer or None")
    n = history.phase.n
    kernel = history.kernel
    independent: list[int] = []
    span: tuple[int, ...] = ()
    for index, row in enumerate(history.endpoint_rows):
        if _reduce(row, span):
            independent.append(index)
            span = canonical_basis(n, span + (row,))
    calls = (len(independent) + 1) * (1 << kernel.dimension)
    if max_gauss_calls is not None and calls > max_gauss_calls:
        raise WorkLimitExceeded(
            f"exact sampling needs at most {calls} Gauss calls, exceeding cap {max_gauss_calls}"
        )
    full_space = AffineSpace(n, 0, (1 << i for i in range(n)))
    parent_mass = _mass_on_affine_space(history, full_space, kernel)
    if parent_mass != 1 << n:
        raise ValueError("exact sampling requires total squared-amplitude mass one")
    ticket = (draw_bits or secrets.randbits)(n) if n else 0
    _check_mask(ticket, n)
    equations: list[tuple[int, int]] = []
    for index in independent:
        row = history.endpoint_rows[index]
        offset = (history.endpoint_offset >> index) & 1
        zero_space = solve_affine(n, equations + [(row, offset)])
        zero_mass = _mass_on_affine_space(history, zero_space, kernel)
        if not 0 <= zero_mass <= parent_mass:
            raise ArithmeticError("endpoint child masses do not partition the parent")
        if ticket < zero_mass:
            equations.append((row, offset))
            parent_mass = zero_mass
        else:
            ticket -= zero_mass
            equations.append((row, offset ^ 1))
            parent_mass -= zero_mass
        if not 0 <= ticket < parent_mass:
            raise ArithmeticError("sample ticket left its exact mass interval")
    fiber = solve_affine(n, equations)
    if fiber is None:
        raise ArithmeticError("a selected positive-mass endpoint has no history")
    return history.endpoint(fiber.origin)


def extract_real_history(
    qubits: int, gates: Iterable[Sequence[object]], *, initial: int = 0
) -> History:
    """Extract a balanced cubic history for an H/Z/CZ/CCZ gate list.

    Gates are tuples such as ('H',0), ('CZ',0,1), ('CCZ',0,1,2).
    Wire numbering is zero based. ``initial`` is the basis input bit mask.
    There is one history coordinate for each H, including overwritten
    output choices. No state vector or truth table is constructed.
    """
    if not isinstance(qubits, int) or qubits < 0:
        raise ValueError("qubits must be a nonnegative integer")
    _check_mask(initial, qubits)
    phase = BooleanPolynomial(0)
    rows = [0] * qubits
    offset = initial
    arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    for raw_gate in gates:
        gate = tuple(raw_gate)
        if not gate or gate[0] not in arity:
            raise ValueError(f"unsupported gate {gate!r}")
        name, wires = gate[0], gate[1:]
        if len(wires) != arity[name] or len(set(wires)) != len(wires):
            raise ValueError(f"wrong or repeated gate wires: {gate!r}")
        if any(not isinstance(wire, int) or not 0 <= wire < qubits for wire in wires):
            raise ValueError(f"gate wire outside the register: {gate!r}")
        if name == "H":
            wire = wires[0]
            new_bit = 1 << phase.n
            terms = [new_bit | bit for bit in _bits(rows[wire])]
            if (offset >> wire) & 1:
                terms.append(new_bit)
            phase = BooleanPolynomial(phase.n + 1, phase.monomials ^ _xor_terms(terms))
            rows[wire] = new_bit
            offset &= ~(1 << wire)
        else:
            product = frozenset((0,))
            for wire in wires:
                form = tuple(_bits(rows[wire])) + ((0,) if (offset >> wire) & 1 else ())
                product = _multiply_terms(product, form)
            phase = phase ^ BooleanPolynomial(phase.n, product)
    return History(phase, tuple(rows), offset)


RANK_THREE_CORE = (9, 10, 12, 14, 18, 20, 21, 35, 36)


def rank_three_block_family(blocks: int, *, spectator_phase: BooleanPolynomial | None = None) -> History:
    """Tensor powers of the displayed six-variable example.

    Each block is ordered (a0,a1,a2,b0,b1,b2); endpoints are all b bits
    followed by spectator bits. Every block has zero common cubic radical
    and is eliminated by one rank-three certificate. Spectators are
    disjoint and need not be easy to evaluate.
    """
    if not isinstance(blocks, int) or blocks < 0:
        raise ValueError("blocks must be nonnegative")
    spectator_phase = spectator_phase or BooleanPolynomial(0)
    terms = [term << (6 * block) for block in range(blocks) for term in RANK_THREE_CORE]
    terms.extend(term << (6 * blocks) for term in spectator_phase.monomials)
    rows = [1 << (6 * block + 3 + i) for block in range(blocks) for i in range(3)]
    rows.extend(1 << (6 * blocks + i) for i in range(spectator_phase.n))
    return History(BooleanPolynomial(6 * blocks + spectator_phase.n, terms), tuple(rows))


def _monomial_components(polynomial: BooleanPolynomial) -> list[tuple[int, ...]]:
    parent = list(range(polynomial.n))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for term in polynomial.monomials:
        indices = [bit.bit_length() - 1 for bit in _bits(term)]
        if indices:
            root = find(indices[0])
            for i in indices[1:]:
                parent[find(i)] = root
    components: dict[int, list[int]] = {}
    for i in range(polynomial.n):
        components.setdefault(find(i), []).append(i)
    return [tuple(values) for _, values in sorted(components.items())]


def find_separated_rank_three_certificate(history: History) -> AffineCertificate | None:
    """Recognize one disjoint coordinate-permuted six-variable core.

    The finder compares ANF connected components with the nine-term core
    under at most 6! coordinate permutations, checks that the three a
    coordinates are absent from the endpoint, and returns its shear.
    It is complete for the explicitly generated separated block family,
    including coordinate permutations. It makes no claim for general
    affine changes of coordinates or arbitrary rank-three involutions.
    """
    for component in _monomial_components(history.phase):
        if len(component) != 6:
            continue
        mask = sum(1 << i for i in component)
        terms = {term for term in history.phase.monomials if term and term & mask}
        for order in permutations(component):
            if any(_matrix_vector(history.endpoint_rows, 1 << i) for i in order[:3]):
                continue
            candidate = {sum(1 << order[j] for j in range(6) if (term >> j) & 1)
                         for term in RANK_THREE_CORE}
            if candidate != terms:
                continue
            matrix = [0] * history.phase.n
            for a, b in zip(order[:3], order[3:]):
                matrix[a] = 1 << b
            return AffineCertificate(tuple(matrix))
    return None


def reduce_separated_blocks(history: History) -> SequenceReduction:
    """Find and verify the declared block reductions until none remains."""
    current = history
    reductions = []
    certificates = []
    while (certificate := find_separated_rank_three_certificate(current)) is not None:
        step = apply_sequence(current, [certificate])
        current = step.history
        reductions.extend(step.reductions)
        certificates.append(certificate)
    return SequenceReduction(current, tuple(reductions), tuple(certificates))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--demo", action="store_true", help="verify and reduce the rank-three block family")
    parser.add_argument("--blocks", type=int, default=2, help="number of separated six-variable blocks")
    args = parser.parse_args()
    if not args.demo:
        parser.print_help()
        return
    history = rank_three_block_family(args.blocks)
    result = reduce_separated_blocks(history)
    print(json.dumps({
        "example": "separated rank-three cores",
        "blocks": args.blocks,
        "original_history_dimension": history.phase.n,
        "original_hidden_dimension": history.kernel.dimension,
        "common_cubic_radical_dimension": common_cubic_radical(history.phase).dimension,
        "automatically_found_and_verified_moves": len(result.reductions),
        "terminal_history_dimension": result.history.phase.n,
        "terminal_hidden_dimension": result.history.kernel.dimension,
        "parity_of_all_output_bits": str(evaluate_terminal_parity(result.history, (1 << len(history.endpoint_rows)) - 1)),
    }, indent=2))


if __name__ == "__main__":
    main()

