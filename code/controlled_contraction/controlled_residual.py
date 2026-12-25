#!/usr/bin/env python3
"""Certified parameterized exact evaluation of residual cubic Boolean charts.

The full Boolean phase is expanded and split into independent variable
components.  A verified coordinate cover of each component's cubic monomials
leaves a quadratic phase on every branch, evaluated by exact Gauss elimination.
The work is polynomial overhead times the SUM of component branch counts.

A supplied independent collection of linear slicing rows can first be extended
to an invertible coordinate change.  The resulting cover is checked on the
complete reduced ANF, so cancellations are respected.  A common factor-rowspace
line is a sufficient, polynomially discoverable special case.

All arithmetic is exact and standard-library only.  A branch cap returns an
explicit unresolved result; it never substitutes an estimate or a hardness
claim.  The structural plan has polynomial size; a completed evaluation
certificate has size proportional to its charged branch work.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, is_dataclass
from fractions import Fraction
from typing import Iterable

from controlled_cubic import (
    Affine, Chart, Poly, add, bits, factor_poly, gf2_rank, inverse, mul, substitute,
)


def _validate_phase(p: Poly, n: int, degree: int = 3) -> None:
    if not isinstance(n, int) or n < 0:
        raise ValueError("dimension must be a nonnegative integer")
    if any(not isinstance(m, int) or m < 0 or m.bit_length() > n
           or m.bit_count() > degree for m in p):
        raise ValueError("phase has an invalid monomial or degree")


def _validate_chart(chart: Chart) -> None:
    _validate_phase(chart.q, chart.n, 2)
    if not isinstance(chart.kappa, (int, Fraction)):
        raise ValueError("normalization must be an exact integer or Fraction")
    for factor in chart.factors:
        if len(factor) != 3:
            raise ValueError("each factor must contain three affine forms")
        for a in factor:
            if (not isinstance(a, Affine) or not isinstance(a.mask, int)
                    or a.mask < 0 or a.mask.bit_length() > chart.n
                    or a.const not in (0, 1)):
                raise ValueError("invalid affine factor")


def _validate_basis(images: tuple[Affine, ...], n: int) -> None:
    if len(images) != n:
        raise ValueError("an affine basis needs one image per original coordinate")
    if any(not isinstance(a, Affine) or a.mask < 0 or a.mask.bit_length() > n
           or a.const not in (0, 1) for a in images):
        raise ValueError("invalid affine basis image")
    if gf2_rank([a.mask for a in images]) != n:
        raise ValueError("the affine change of coordinates is not invertible")


def expanded_phase(chart: Chart, basis_images: tuple[Affine, ...] | None = None) -> Poly:
    """Reduced ANF of the entire phase, after an optional affine bijection."""
    _validate_chart(chart)
    p = chart.q
    for factor in chart.factors:
        p = add(p, factor_poly(factor))
    if basis_images is not None:
        _validate_basis(basis_images, chart.n)
        p = substitute(p, list(basis_images))
    _validate_phase(p, chart.n)
    return p


@dataclass(frozen=True)
class ComponentPlan:
    # Global variables in the chosen affine coordinates; phase uses local bits.
    variables: tuple[int, ...]
    phase: Poly
    cover: tuple[int, ...]
    packing: tuple[int, ...]

    @property
    def n(self) -> int:
        return len(self.variables)

    @property
    def branches(self) -> int:
        return 1 << len(self.cover)


@dataclass(frozen=True)
class ResidualPlan:
    n: int
    kappa: Fraction
    phase: Poly
    constant: int
    components: tuple[ComponentPlan, ...]
    basis_images: tuple[Affine, ...] | None = None
    selection: str = "greedy_coordinate"

    @property
    def planned_branches(self) -> int:
        return sum(component.branches for component in self.components)


def _split_components(p: Poly, n: int) -> tuple[int, tuple[tuple[tuple[int, ...], Poly], ...]]:
    """Connect every pair co-occurring in any non-linear monomial."""
    parent = list(range(n))

    def root(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(i: int, j: int) -> None:
        a, b = root(i), root(j)
        if a != b:
            parent[max(a, b)] = min(a, b)

    for m in p:
        indices = list(bits(m))
        for i in indices[1:]:
            union(indices[0], i)
    groups: dict[int, list[int]] = {}
    for i in range(n):
        groups.setdefault(root(i), []).append(i)
    out = []
    for variables in sorted(groups.values(), key=lambda values: values[0]):
        position = {v: i for i, v in enumerate(variables)}
        group_mask = sum(1 << v for v in variables)
        local = frozenset(sum(1 << position[v] for v in bits(m))
                          for m in p if m and m & group_mask)
        out.append((tuple(variables), local))
    return int(0 in p), tuple(out)


def _verify_cover(p: Poly, n: int, cover: tuple[int, ...]) -> None:
    if tuple(sorted(set(cover))) != cover or any(i < 0 or i >= n for i in cover):
        raise ValueError("cover coordinates must be distinct, sorted, and in range")
    mask = sum(1 << i for i in cover)
    if any(m.bit_count() == 3 and not m & mask for m in p):
        raise ValueError("the supplied coordinates miss a cubic monomial")


def _verify_packing(p: Poly, packing: tuple[int, ...]) -> None:
    used = 0
    for m in packing:
        if m not in p or m.bit_count() != 3 or m & used:
            raise ValueError("packing must contain disjoint cubic monomials")
        used |= m


def greedy_cover(p: Poly, n: int, prune: bool = True) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """A maximal disjoint-edge packing certifies nu <= tau <= k <= 3*nu.

    Here tau is the minimum coordinate cover size in this chosen basis.
    Optional deletion makes the cover inclusion-minimal, not minimum-cardinality.
    """
    _validate_phase(p, n)
    edges = sorted(m for m in p if m.bit_count() == 3)
    used = 0
    packing = []
    for m in edges:
        if not m & used:
            packing.append(m)
            used |= m
    if prune:
        for i in list(bits(used)):
            candidate = used ^ (1 << i)
            if all(m & candidate for m in edges):
                used = candidate
    cover = tuple(bits(used))
    _verify_cover(p, n, cover)
    _verify_packing(p, tuple(packing))
    return cover, tuple(packing)


def build_plan(chart: Chart, *, basis_images: Iterable[Affine] | None = None,
               coordinate_cover: Iterable[int] | None = None,
               prune: bool = True, selection: str = "greedy_coordinate") -> ResidualPlan:
    """Build a polynomial-size structural certificate without branch evaluation.

    coordinate_cover, when supplied, uses global coordinates after basis_images.
    Its intersections with the independent components become local covers.
    """
    basis = None if basis_images is None else tuple(basis_images)
    p = expanded_phase(chart, basis)
    cover = None if coordinate_cover is None else tuple(sorted(set(coordinate_cover)))
    if cover is not None:
        _verify_cover(p, chart.n, cover)
    constant, split = _split_components(p, chart.n)
    components = []
    for variables, local in split:
        greedy, packing = greedy_cover(local, len(variables), prune=prune)
        selected = greedy if cover is None else tuple(i for i, v in enumerate(variables) if v in cover)
        components.append(ComponentPlan(variables, local, selected, packing))
    plan = ResidualPlan(chart.n, Fraction(chart.kappa), p, constant,
                        tuple(components), basis, selection)
    verify_plan(chart, plan)
    return plan


def verify_plan(chart: Chart, plan: ResidualPlan) -> bool:
    """Polynomial verification of basis, full-phase split, cover, and lower bound."""
    p = expanded_phase(chart, plan.basis_images)
    constant, split = _split_components(p, chart.n)
    if (plan.n != chart.n or plan.kappa != chart.kappa or plan.phase != p
            or plan.constant != constant or len(plan.components) != len(split)):
        raise ValueError("plan is not a decomposition of this source chart")
    for component, (variables, local) in zip(plan.components, split):
        if component.variables != variables or component.phase != local:
            raise ValueError("component partition or phase is incorrect")
        _verify_cover(local, len(variables), component.cover)
        _verify_packing(local, component.packing)
    return True


def slicing_basis(rows: Iterable[int], n: int) -> tuple[Affine, ...]:
    """Return x = T^{-1} y, with supplied rows P as the first rows of T."""
    selected = list(rows)
    if any(not isinstance(r, int) or r <= 0 or r.bit_length() > n for r in selected):
        raise ValueError("slicing rows must be nonzero n-bit linear forms")
    if gf2_rank(selected) != len(selected):
        raise ValueError("slicing rows must be linearly independent")
    for i in range(n):
        if gf2_rank(selected + [1 << i]) > len(selected):
            selected.append(1 << i)
    return tuple(Affine(r) for r in inverse(selected))


def build_linear_slice_plan(chart: Chart, rows: Iterable[int]) -> ResidualPlan:
    """Verify zero degree-three part after restriction to ker(P), then plan cosets.

    The check on the transformed ANF certifies all affine cosets simultaneously.
    Arbitrary rows are rejected if any purely unsliced cubic term survives.
    Lower-degree terms may survive: xyz restricted to x=y becomes xz.
    Components may reduce the work further than enumerating all 2**rank(P) fibers.
    """
    rows = tuple(rows)
    return build_plan(chart, basis_images=slicing_basis(rows, chart.n),
                      coordinate_cover=range(len(rows)), selection="supplied_linear_slices")


def common_factor_line(chart: Chart) -> int | None:
    """Find a shared nonzero line in all rank-three factor rowspaces.

    Rank-at-most-two factors already have quadratic phase.  Return 0 when no
    rank-three factor remains, and None when this sufficient test finds no line.
    Failure is not a certificate that no useful linear slicing exists.
    """
    _validate_chart(chart)
    common: set[int] | None = None
    for factor in chart.factors:
        rows = [a.mask for a in factor]
        if gf2_rank(rows) < 3:
            continue
        space = {rows[0] * (a & 1) ^ rows[1] * ((a >> 1) & 1)
                 ^ rows[2] * ((a >> 2) & 1) for a in range(1, 8)}
        common = space if common is None else common & space
        if not common:
            return None
    return 0 if common is None else min(common)


def build_common_line_plan(chart: Chart) -> ResidualPlan | None:
    line = common_factor_line(chart)
    if line is None:
        return None
    return build_linear_slice_plan(chart, () if line == 0 else (line,))


def restrict_coordinates(p: Poly, n: int, cover: tuple[int, ...], assignment: int) -> Poly:
    """The ANF of one coordinate fiber, with remaining variables compressed."""
    if not 0 <= assignment < (1 << len(cover)):
        raise ValueError("assignment is outside the cover cube")
    fixed = sum(1 << i for i in cover)
    ones = sum(1 << i for j, i in enumerate(cover) if (assignment >> j) & 1)
    zeroes = fixed ^ ones
    remaining = [i for i in range(n) if not (fixed >> i) & 1]
    positions = {v: i for i, v in enumerate(remaining)}
    out: set[int] = set()
    for m in p:
        if m & zeroes:
            continue
        reduced = sum(1 << positions[v] for v in bits(m & ~fixed))
        if reduced in out:
            out.remove(reduced)
        else:
            out.add(reduced)
    return frozenset(out)


@dataclass(frozen=True)
class GaussCertificate:
    n: int
    value: int
    rank: int
    radical_dimension: int
    final_constant: int
    radical_character: int
    pivots: tuple[tuple[int, int], ...]


def quadratic_gauss(p: Poly, n: int) -> GaussCertificate:
    """Exact sum of (-1)**p with an explicit quadratic elimination certificate."""
    _validate_phase(p, n, 2)
    active = (1 << n) - 1
    pivots = []
    while True:
        edge = next((m for m in sorted(p) if m.bit_count() == 2), None)
        if edge is None:
            break
        i, j = tuple(bits(edge))
        ib, jb = 1 << i, 1 << j
        if edge & active != edge:
            raise ArithmeticError("elimination reintroduced an eliminated variable")
        a = frozenset(m ^ ib for m in p if m & ib and not m & jb)
        b = frozenset(m ^ jb for m in p if m & jb and not m & ib)
        rest = frozenset(m for m in p if not m & edge)
        p = add(rest, mul(a, b))
        active ^= edge
        pivots.append((i, j))
    character = 0
    for m in p:
        character |= m
    rank = 2 * len(pivots)
    constant = int(0 in p)
    value = 0 if character else (1 - 2 * constant) * (1 << (n - len(pivots)))
    return GaussCertificate(n, value, rank, n - rank, constant, character, tuple(pivots))


@dataclass(frozen=True)
class BranchCertificate:
    assignment: int
    gauss: GaussCertificate


@dataclass(frozen=True)
class ComponentEvaluation:
    index: int
    value: int
    branches: tuple[BranchCertificate, ...]


@dataclass(frozen=True)
class ResidualEvaluation:
    status: str
    value: Fraction | None
    reason: str
    plan: ResidualPlan
    max_branches: int
    used_branches: int
    evaluated: tuple[ComponentEvaluation, ...]
    unresolved_components: tuple[int, ...]


def evaluate_residual(chart: Chart, *, max_branches: int = 4096,
                      plan: ResidualPlan | None = None) -> ResidualEvaluation:
    """Evaluate only complete components within a total Gauss-call budget.

    Components are attempted in increasing branch-count order.  A completed
    zero component certifies the whole answer immediately.  Otherwise an
    insufficient budget yields status='unresolved', value=None, and the exact
    structural plan and completed component certificates for inspection.
    """
    if not isinstance(max_branches, int) or max_branches < 0:
        raise ValueError("max_branches must be a nonnegative integer")
    plan = build_plan(chart) if plan is None else plan
    verify_plan(chart, plan)
    all_indices = tuple(range(len(plan.components)))
    if plan.kappa == 0:
        return ResidualEvaluation("exact", Fraction(0), "zero_scalar", plan,
                                  max_branches, 0, (), all_indices)
    order = sorted(all_indices, key=lambda i: (plan.components[i].branches,
                                              plan.components[i].n, i))
    evaluated = []
    used = 0
    for index in order:
        component = plan.components[index]
        if used + component.branches > max_branches:
            break
        branches = []
        total = 0
        for assignment in range(component.branches):
            restricted = restrict_coordinates(component.phase, component.n,
                                              component.cover, assignment)
            gauss = quadratic_gauss(restricted, component.n - len(component.cover))
            total += gauss.value
            branches.append(BranchCertificate(assignment, gauss))
        used += component.branches
        evaluated.append(ComponentEvaluation(index, total, tuple(branches)))
        if total == 0:
            unresolved = tuple(i for i in all_indices if i not in {e.index for e in evaluated})
            return ResidualEvaluation("exact", Fraction(0), "zero_component", plan,
                                      max_branches, used, tuple(evaluated), unresolved)
    unresolved = tuple(i for i in all_indices if i not in {e.index for e in evaluated})
    if unresolved:
        return ResidualEvaluation("unresolved", None, "branch_cap", plan,
                                  max_branches, used, tuple(evaluated), unresolved)
    value = plan.kappa * (1 - 2 * plan.constant)
    for result in evaluated:
        value *= result.value
    return ResidualEvaluation("exact", value, "all_components", plan,
                              max_branches, used, tuple(evaluated), ())


def verify_evaluation(chart: Chart, result: ResidualEvaluation) -> bool:
    """Verify the completed certificate in time polynomial in its explicit size."""
    verify_plan(chart, result.plan)
    seen = set()
    used = 0
    product = result.plan.kappa * (1 - 2 * result.plan.constant)
    for evaluated in result.evaluated:
        if evaluated.index in seen or not 0 <= evaluated.index < len(result.plan.components):
            raise ValueError("invalid or repeated component index")
        seen.add(evaluated.index)
        component = result.plan.components[evaluated.index]
        if len(evaluated.branches) != component.branches:
            raise ValueError("a completed component must include every assignment")
        total = 0
        for assignment, branch in enumerate(evaluated.branches):
            if branch.assignment != assignment:
                raise ValueError("branch assignments are missing or out of order")
            restricted = restrict_coordinates(component.phase, component.n,
                                              component.cover, assignment)
            correct = quadratic_gauss(restricted, component.n - len(component.cover))
            if branch.gauss != correct:
                raise ValueError("quadratic certificate does not verify")
            total += correct.value
        if total != evaluated.value:
            raise ValueError("component sum is incorrect")
        product *= total
        used += len(evaluated.branches)
    remaining = tuple(i for i in range(len(result.plan.components)) if i not in seen)
    if (result.unresolved_components != remaining or result.used_branches != used
            or used > result.max_branches or result.max_branches < 0):
        raise ValueError("work ledger or remaining-component list is incorrect")
    zero = result.plan.kappa == 0 or any(e.value == 0 for e in result.evaluated)
    if result.status == "exact":
        if remaining and not zero:
            raise ValueError("unevaluated nonzero components prevent an exact answer")
        if result.value != (Fraction(0) if zero else product):
            raise ValueError("the claimed exact value is incorrect")
    elif result.status == "unresolved":
        if result.value is not None or not remaining or zero:
            raise ValueError("unresolved status is inconsistent with the certificate")
    else:
        raise ValueError("unknown result status")
    return True


def evaluation_summary(result: ResidualEvaluation) -> dict:
    """Compact, JSON-ready resource and outcome summary; no hidden certificate."""
    return {
        "status": result.status, "value": None if result.value is None else str(result.value),
        "reason": result.reason, "dimension": result.plan.n,
        "selection": result.plan.selection, "components": len(result.plan.components),
        "component_dimensions": [c.n for c in result.plan.components],
        "component_cover_sizes": [len(c.cover) for c in result.plan.components],
        "component_packing_lower_bounds": [len(c.packing) for c in result.plan.components],
        "planned_branches": result.plan.planned_branches,
        "used_branches": result.used_branches, "branch_cap": result.max_branches,
        "unresolved_components": list(result.unresolved_components),
    }


def certificate_data(value):
    """Convert a dataclass certificate to plain JSON data for an audit record."""
    if is_dataclass(value):
        return {key: certificate_data(item) for key, item in asdict(value).items()}
    if isinstance(value, dict):
        return {key: certificate_data(item) for key, item in value.items()}
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, frozenset):
        return sorted(value)
    if isinstance(value, (tuple, list)):
        return [certificate_data(item) for item in value]
    return value
