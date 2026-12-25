#!/usr/bin/env python3
"""Exact rational open Gaussian kernels, with affine support and quadratic phase.

Variable order in GaussianChart is internal bits first, then boundary bits.
Normalization uses counting measure; all averaging/sewing factors are explicit.
Production functions use only polynomial ANF and binary-linear-algebra work.
No full boundary table or internal assignment enumeration occurs here.

This implementation uses Fraction scalars.  The accompanying theorem also
permits fixed number fields such as Q(sqrt(2)); that extension is not claimed
by this module.  Pure coordinate sewing does not certify physical frame maps:
their bijectivity and affine-transition identities are separate certificates.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable

from controlled_cubic import Affine, Poly, add, bits, gf2_rank, mul, quadratic_rank, substitute


def _dimension(n: int) -> None:
    if not isinstance(n, int) or n < 0:
        raise ValueError("dimensions must be nonnegative integers")


def _phase(p: Poly, n: int) -> None:
    if not isinstance(p, frozenset) or any(not isinstance(m, int) or m < 0
            or m.bit_length() > n or m.bit_count() > 2 for m in p):
        raise ValueError("phase must be an explicit quadratic Boolean ANF")


def _equation(q: Affine, n: int) -> None:
    if (not isinstance(q, Affine) or not isinstance(q.mask, int) or q.mask < 0
            or q.mask.bit_length() > n or q.const not in (0, 1)):
        raise ValueError("invalid affine equation")


def _scalar(kappa) -> Fraction:
    if not isinstance(kappa, (int, Fraction)):
        raise ValueError("only exact rational scalars are implemented")
    return Fraction(kappa)


def _xor(a: Affine, b: Affine) -> Affine:
    return Affine(a.mask ^ b.mask, a.const ^ b.const)


def _value(p: Poly, x: int) -> int:
    return sum((x & m) == m for m in p) & 1


@dataclass(frozen=True)
class GaussianChart:
    """kappa * sum_internal (-1)^phase * product[eq == 0]."""
    internal_bits: int
    boundary_bits: int
    phase: Poly = frozenset()
    equations: tuple[Affine, ...] = ()
    kappa: Fraction = Fraction(1)

    def validate(self) -> None:
        _dimension(self.internal_bits)
        _dimension(self.boundary_bits)
        n = self.internal_bits + self.boundary_bits
        _phase(self.phase, n)
        for equation in self.equations:
            _equation(equation, n)
        _scalar(self.kappa)


@dataclass(frozen=True)
class BoundaryKernel:
    """A symbolic function kappa * (-1)^phase * product[support == 0]."""
    boundary_bits: int
    phase: Poly = frozenset()
    support: tuple[Affine, ...] = ()
    kappa: Fraction = Fraction(1)

    def validate(self) -> None:
        _dimension(self.boundary_bits)
        _phase(self.phase, self.boundary_bits)
        for equation in self.support:
            _equation(equation, self.boundary_bits)
        _scalar(self.kappa)

    def value(self, boundary: int) -> Fraction:
        """One point query, not a boundary-table expansion."""
        self.validate()
        if (not isinstance(boundary, int) or boundary < 0
                or boundary.bit_length() > self.boundary_bits):
            raise ValueError("boundary value is outside its register")
        if any(q.value(boundary) for q in self.support):
            return Fraction(0)
        return _scalar(self.kappa) * (1 - 2 * _value(self.phase, boundary))


def _support_rref(equations: Iterable[Affine], n: int):
    """Return independent affine rows, or None for inconsistent support."""
    pivots: dict[int, Affine] = {}
    for row in equations:
        _equation(row, n)
        while row.mask:
            pivot = (row.mask & -row.mask).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row = _xor(row, pivots[pivot])
        if not row.mask and row.const:
            return None
    for pivot in sorted(pivots, reverse=True):
        for earlier in sorted(p for p in pivots if p < pivot):
            if pivots[earlier].mask >> pivot & 1:
                pivots[earlier] = _xor(pivots[earlier], pivots[pivot])
    return tuple(pivots[p] for p in sorted(pivots))


def canonical_key(kernel: BoundaryKernel) -> tuple:
    """Complete semantic key for the ordered boundary function, in polynomial work.

    Dataclass equality is only presentation equality: phases may differ away
    from the affine support.  This key solves a canonical support
    parametrization, restricts the phase, and absorbs its constant into the
    scalar.  All zero presentations on one boundary dimension share a key.
    No boundary values are enumerated.  Physical boundary types beyond this
    ordered coordinate register remain the caller's responsibility.
    """
    kernel.validate()
    n = kernel.boundary_bits
    scalar = _scalar(kernel.kappa)
    support = _support_rref(kernel.support, n)
    if not scalar or support is None:
        return ("zero", n)
    pivots = {(eq.mask & -eq.mask).bit_length() - 1: eq for eq in support}
    free = tuple(i for i in range(n) if i not in pivots)
    free_position = {original: j for j, original in enumerate(free)}
    images = []
    for i in range(n):
        if i in free_position:
            images.append(Affine(1 << free_position[i]))
        else:
            equation = pivots[i]
            mask = 0
            for j in bits(equation.mask ^ (1 << i)):
                if j not in free_position:
                    raise ArithmeticError("affine support is not in reduced form")
                mask ^= 1 << free_position[j]
            images.append(Affine(mask, equation.const))
    phase = substitute(kernel.phase, images)
    if 0 in phase:
        scalar = -scalar
        phase = phase ^ frozenset({0})
    return ("gaussian", n, tuple((q.mask, q.const) for q in support),
            scalar, tuple(sorted(phase)))


def equivalent(left: BoundaryKernel, right: BoundaryKernel) -> bool:
    """Exact equality on every value of the same ordered boundary register."""
    return canonical_key(left) == canonical_key(right)


def normalize_kernel(chart: GaussianChart) -> tuple[BoundaryKernel, dict]:
    """Eliminate every internal bit without enumerating boundary assignments.

    Let h=rank(H), k=s-h and r=rank(B_Q restricted to ker H).
    The output is zero or kappa*2^(k-r/2) times a quadratic sign
    and affine boundary support.  The witness retains an affine
    parametrization, eliminated pair indices, and radical equations.
    """
    chart.validate()
    s, b = chart.internal_bits, chart.boundary_bits
    internal_mask = (1 << s) - 1

    # Echelon elimination pivots ONLY on internal variables.  Rows with no
    # internal coefficient are retained as compatibility tests on the boundary.
    pivots: dict[int, Affine] = {}
    projected = []
    for row in chart.equations:
        while row.mask & internal_mask:
            part = row.mask & internal_mask
            pivot = (part & -part).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row = _xor(row, pivots[pivot])
        if not row.mask & internal_mask:
            projected.append(Affine(row.mask >> s, row.const))
    h = len(pivots)
    free = tuple(i for i in range(s) if i not in pivots)
    k = len(free)
    images: list[Affine | None] = [None] * s
    for j, original in enumerate(free):
        images[original] = Affine(1 << j)
    for pivot in sorted(pivots, reverse=True):
        row = pivots[pivot]
        image = Affine((row.mask >> s) << k, row.const)
        for j in bits((row.mask & internal_mask) ^ (1 << pivot)):
            if images[j] is None:
                raise ArithmeticError("internal affine echelon order is invalid")
            image = _xor(image, images[j])
        images[pivot] = image
    if any(image is None for image in images):
        raise ArithmeticError("internal affine parametrization is incomplete")
    affine_images = tuple(images) + tuple(Affine(1 << (k + j)) for j in range(b))
    p = substitute(chart.phase, list(affine_images))
    remaining_mask = (1 << k) - 1
    internal_phase = frozenset(m for m in p if not m >> k)
    restricted_rank = quadratic_rank(internal_phase, k)
    pairs = []

    # A paired sum is 2*(-1)^(C+A*B), retaining all constants and all
    # couplings to the still-internal and external variables.
    while True:
        pair = next((m for m in sorted(p)
                     if m.bit_count() == 2 and m & remaining_mask == m), None)
        if pair is None:
            break
        i, j = tuple(bits(pair))
        xi, xj = 1 << i, 1 << j
        first = frozenset(m ^ xi for m in p if m & xi and not m & xj)
        second = frozenset(m ^ xj for m in p if m & xj and not m & xi)
        rest = frozenset(m for m in p if not m & (xi | xj))
        p = add(rest, mul(first, second))
        remaining_mask ^= pair
        pairs.append((i, j))
    if 2 * len(pairs) != restricted_rank:
        raise ArithmeticError("pair elimination disagrees with restricted polarization rank")

    radical = []
    for i in bits(remaining_mask):
        char = frozenset(m ^ (1 << i) for m in p if m >> i & 1)
        if any(m & ((1 << k) - 1) or m.bit_count() > 1 for m in char):
            raise ArithmeticError("a radical character is not affine in the boundary")
        mask = 0
        for m in char:
            if m:
                mask ^= m >> k
        radical.append(Affine(mask, int(0 in char)))
    boundary_phase = frozenset(m >> k for m in p if not m & ((1 << k) - 1))
    support = _support_rref(tuple(projected) + tuple(radical), b)
    exponent = k - len(pairs)
    scalar = _scalar(chart.kappa) * (1 << exponent)
    zero_reason = ("zero_scalar" if not scalar else
                   "inconsistent_boundary_support" if support is None else None)
    if zero_reason:
        kernel = BoundaryKernel(b, frozenset(), (), Fraction(0))
    else:
        kernel = BoundaryKernel(b, boundary_phase, support, scalar)
    kernel.validate()
    witness = {
        "internal_bits": s, "boundary_bits": b,
        "affine_internal_rank": h, "free_internal_dimension": k,
        "restricted_quadratic_rank": restricted_rank,
        "paired_internal_blocks": len(pairs),
        "radical_internal_bits": k - restricted_rank,
        "scalar_power": exponent, "input_scalar": _scalar(chart.kappa),
        "output_scalar": kernel.kappa, "zero_reason": zero_reason,
        "boundary_constraint_rank": None if support is None else len(support),
        "affine_parametrization": affine_images,
        "projected_boundary_tests": tuple(projected),
        "internal_pairs": tuple(pairs), "radical_tests": tuple(radical),
        "enumerated_assignments": 0,
    }
    return kernel, witness


def sew(left: BoundaryKernel, right: BoundaryKernel,
        left_seam: tuple[int, ...], right_seam: tuple[int, ...], *,
        nu: Fraction = Fraction(1),
        transition_rows: tuple[int, ...] | None = None,
        transition_shift: int = 0) -> tuple[BoundaryKernel, dict]:
    """Sum matched boundary coordinates with explicit scalar nu.

    Seam tuple order pairs the selected coordinates.  The right seam equals
    T*(left seam)+t; T defaults to identity and must be invertible.
    Output order is unsewn left bits, then unsewn right bits, each in original
    order.  This is coordinate composition; frame identities need separate
    verification.  Empty seams give a tensor product.
    """
    left.validate()
    right.validate()
    _scalar(nu)
    for selected, n in ((left_seam, left.boundary_bits),
                        (right_seam, right.boundary_bits)):
        if (len(set(selected)) != len(selected)
                or any(not isinstance(j, int) or j < 0 or j >= n for j in selected)):
            raise ValueError("seam coordinates must be distinct valid indices")
    if len(left_seam) != len(right_seam):
        raise ValueError("seam dimensions must agree")
    m = len(left_seam)
    rows = tuple(1 << j for j in range(m)) if transition_rows is None else tuple(transition_rows)
    if (len(rows) != m or any(not isinstance(row, int) or row < 0
                             or row.bit_length() > m for row in rows)
            or gf2_rank(list(rows)) != m
            or not isinstance(transition_shift, int) or transition_shift < 0
            or transition_shift.bit_length() > m):
        raise ValueError("the seam transition must be an affine bijection")
    left_retained = tuple(i for i in range(left.boundary_bits) if i not in left_seam)
    right_retained = tuple(i for i in range(right.boundary_bits) if i not in right_seam)
    left_images = [None] * left.boundary_bits
    right_images = [None] * right.boundary_bits
    for j, i in enumerate(left_seam):
        left_images[i] = Affine(1 << j)
    for j, i in enumerate(right_seam):
        right_images[i] = Affine(rows[j], transition_shift >> j & 1)
    for j, i in enumerate(left_retained):
        left_images[i] = Affine(1 << (m + j))
    for j, i in enumerate(right_retained):
        right_images[i] = Affine(1 << (m + len(left_retained) + j))
    phase = add(substitute(left.phase, left_images), substitute(right.phase, right_images))
    equations = tuple(q.compose(left_images) for q in left.support)
    equations += tuple(q.compose(right_images) for q in right.support)
    chart = GaussianChart(m, len(left_retained) + len(right_retained), phase, equations,
                          _scalar(nu) * _scalar(left.kappa) * _scalar(right.kappa))
    kernel, witness = normalize_kernel(chart)
    witness.update(
        left_retained=left_retained, right_retained=right_retained,
        left_seam=tuple(left_seam), right_seam=tuple(right_seam),
        transition_rows=rows, transition_shift=transition_shift, sewing_scalar=_scalar(nu),
    )
    return kernel, witness

