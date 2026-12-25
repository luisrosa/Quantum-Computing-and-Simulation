#!/usr/bin/env python3
"""Exact quadratic phase/constraint closure with certified capped terminals.

Target: kappa * sum_x (-1)^phase(x) * product_i 1[constraint_i(x)==0].
All phases and tests are explicit Boolean ANFs of degree at most two.  The
polynomial preprocessor extracts affine consequences IN THE CURRENT LINEAR
TEST SPAN, substitutes them, and eliminates the common joint polar radical.
It does not compute every logical consequence of a quadratic system.

Residual terminals are the Fourier dual over independent tests, or a verified
linear slicing that makes every test affine on every fiber.  A polynomial
rank-at-most-two polarization-space recognizer supplies star/top slices of
dimension at most one/two.  Exact work is capped before enumeration; over-cap
results are unresolved and contain no numerical answer.  All scalars are
Fractions.  No original manuscript or baseline implementation is modified.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable

from controlled_cubic import Affine, Chart, Poly, add, bits, gf2_rank, substitute
from controlled_layered import affine_solution
from controlled_residual import (
    GaussCertificate, expanded_phase, quadratic_gauss, restrict_coordinates, slicing_basis,
)


def validate_phase(p: Poly, n: int, degree: int = 2) -> None:
    if not isinstance(n, int) or n < 0:
        raise ValueError("dimension must be a nonnegative integer")
    if any(not isinstance(m, int) or m < 0 or m.bit_length() > n
           or m.bit_count() > degree for m in p):
        raise ValueError("invalid Boolean phase monomial or degree")


def phase_value(p: Poly, x: int) -> int:
    return sum((x & m) == m for m in p) & 1


def affine_images(n: int, columns: Iterable[int], offset: int = 0) -> tuple[Affine, ...]:
    """Images of x-coordinates under x = offset + sum_j columns[j] * y_j."""
    columns = tuple(columns)
    if offset < 0 or offset.bit_length() > n or any(v < 0 or v.bit_length() > n for v in columns):
        raise ValueError("affine parametrization is outside its ambient dimension")
    return tuple(Affine(sum(1 << j for j, v in enumerate(columns) if v >> i & 1), offset >> i & 1)
                 for i in range(n))


def polarization_rows(p: Poly, n: int) -> tuple[int, ...]:
    rows = [0] * n
    for m in p:
        if m.bit_count() == 2:
            i, j = tuple(bits(m))
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return tuple(rows)


def independent_vectors(vectors: Iterable[int]) -> tuple[int, ...]:
    basis = []
    for v in vectors:
        if gf2_rank(basis + [v]) > len(basis):
            basis.append(v)
    return tuple(basis)


@dataclass(frozen=True)
class QuadraticConstraintChart:
    n: int
    phase: Poly
    constraints: tuple[Poly, ...]
    kappa: Fraction = Fraction(1)

    def validate(self) -> None:
        validate_phase(self.phase, self.n)
        for q in self.constraints:
            validate_phase(q, self.n)
        if not isinstance(self.kappa, (int, Fraction)):
            raise ValueError("kappa must be an exact integer or Fraction")

    def direct_sum(self, max_n: int = 18) -> Fraction:
        """Bounded independent definition, used only by diagnostics."""
        self.validate()
        if self.n > max_n:
            raise ValueError("direct diagnostic sum exceeds its dimension cap")
        return Fraction(self.kappa) * sum(
            1 - 2 * phase_value(self.phase, x) for x in range(1 << self.n)
            if all(phase_value(q, x) == 0 for q in self.constraints))


@dataclass(frozen=True)
class MultiplierCertificate:
    source: Chart
    multipliers: tuple[int, ...]
    base_coordinates: tuple[int, ...]
    output: QuadraticConstraintChart


def compile_multipliers(source: Chart, multipliers: Iterable[int]) -> MultiplierCertificate:
    """Verify F=Q(x)+sum_i y_i q_i(x), then sum the SUPPLIED multiplier set.

    This is a checked interface, not automatic discovery of a universal
    decomposition.  Q and all q_i must have degree at most two, and no monomial
    may contain two selected multipliers.  The output coefficient is kappa*2^k.
    """
    p = expanded_phase(source)
    chosen = tuple(multipliers)
    if tuple(sorted(set(chosen))) != chosen or any(i < 0 or i >= source.n for i in chosen):
        raise ValueError("multiplier coordinates must be sorted, distinct, and in range")
    base = tuple(i for i in range(source.n) if i not in chosen)
    base_positions = {v: i for i, v in enumerate(base)}
    multiplier_positions = {v: i for i, v in enumerate(chosen)}
    selected_mask = sum(1 << i for i in chosen)
    phase = set()
    tests = [set() for _ in chosen]
    for monomial in p:
        selected = monomial & selected_mask
        if selected.bit_count() > 1:
            raise ValueError("the phase is not jointly affine in the supplied multipliers")
        remainder = monomial ^ selected
        if remainder.bit_count() > 2:
            raise ValueError("the multiplier-free phase is not quadratic")
        translated = sum(1 << base_positions[v] for v in bits(remainder))
        target = phase if not selected else tests[multiplier_positions[selected.bit_length() - 1]]
        target.add(translated)
    output = QuadraticConstraintChart(len(base), frozenset(phase),
                                      tuple(frozenset(q) for q in tests),
                                      Fraction(source.kappa) * (1 << len(chosen)))
    output.validate()
    return MultiplierCertificate(source, chosen, base, output)


def verify_multiplier_certificate(certificate: MultiplierCertificate) -> bool:
    if compile_multipliers(certificate.source, certificate.multipliers) != certificate:
        raise ValueError("multiplier coefficient or decomposition certificate is incorrect")
    return True


def _constraint_basis(constraints: tuple[Poly, ...]) -> tuple[tuple[Poly, ...], tuple[int, ...]]:
    """Echelon basis with quadratic columns before affine columns; retain combinations."""
    pivots: dict[int, tuple[Poly, int]] = {}
    for index, original in enumerate(constraints):
        row, witness = original, 1 << index
        while row:
            pivot = max(row, key=lambda m: (m.bit_count(), m))
            if pivot not in pivots:
                pivots[pivot] = (row, witness)
                break
            previous, combination = pivots[pivot]
            row, witness = add(row, previous), witness ^ combination
    ordered = [pivots[p] for p in sorted(pivots, key=lambda m: (m.bit_count(), m), reverse=True)]
    return tuple(row for row, _ in ordered), tuple(witness for _, witness in ordered)


def _zero_chart() -> QuadraticConstraintChart:
    return QuadraticConstraintChart(0, frozenset(), (), Fraction(0))


def _normalize(chart: QuadraticConstraintChart) -> tuple[QuadraticConstraintChart, dict]:
    rows, combinations = _constraint_basis(chart.constraints)
    for row, combination in zip(rows, combinations):
        if row == frozenset({0}):
            return _zero_chart(), {"row_combinations": combinations,
                                   "contradiction_combination": combination}
    return QuadraticConstraintChart(chart.n, chart.phase, rows, Fraction(chart.kappa)), {
        "row_combinations": combinations, "contradiction_combination": None}


def _affine_step(chart: QuadraticConstraintChart) -> tuple[QuadraticConstraintChart, dict] | None:
    selected = tuple(i for i, q in enumerate(chart.constraints) if q and all(m.bit_count() <= 1 for m in q))
    if not selected:
        return None
    equations = tuple(Affine(sum(m for m in chart.constraints[i] if m), int(0 in chart.constraints[i]))
                      for i in selected)
    solution = affine_solution(equations, chart.n)
    if solution is None:
        return _zero_chart(), {"selected_tests": selected, "inconsistent": True}
    offset, columns, rank = solution
    images = affine_images(chart.n, columns, offset)
    output = QuadraticConstraintChart(len(columns), substitute(chart.phase, list(images)),
                                      tuple(substitute(q, list(images)) for q in chart.constraints),
                                      Fraction(chart.kappa))
    if rank == 0:
        raise ArithmeticError("a normalized nonzero affine test must lower dimension")
    return output, {"selected_tests": selected, "inconsistent": False,
                    "offset": offset, "columns": columns, "constraint_rank": rank,
                    "images": images, "scalar_factor": 1}


def joint_radical_step(chart: QuadraticConstraintChart) -> tuple[QuadraticConstraintChart, dict] | None:
    """Exact quotient by the common polar radical of phase AND every test."""
    chart.validate()
    equations = tuple(Affine(row) for p in (chart.phase,) + chart.constraints
                      for row in polarization_rows(p, chart.n))
    solution = affine_solution(equations, chart.n)
    if solution is None:
        raise ArithmeticError("a homogeneous radical system cannot be inconsistent")
    _, radical, _ = solution
    r = len(radical)
    if r == 0:
        return None
    spanning = list(radical)
    complement = []
    for i in range(chart.n):
        if gf2_rank(spanning + [1 << i]) > len(spanning):
            spanning.append(1 << i)
            complement.append(1 << i)
    tests = chart.constraints
    L = tuple(sum((phase_value(q, v) ^ phase_value(q, 0)) << j for j, v in enumerate(radical))
              for q in tests)
    ell = sum((phase_value(chart.phase, v) ^ phase_value(chart.phase, 0)) << j
              for j, v in enumerate(radical))
    transposed = tuple(Affine(sum(((row >> j) & 1) << i for i, row in enumerate(L)), ell >> j & 1)
                       for j in range(r))
    compatible = affine_solution(transposed, len(tests))
    witness = {"radical_columns": radical, "complement_columns": tuple(complement),
               "test_characters": L, "phase_character": ell}
    if compatible is None:
        kernel = affine_solution(tuple(Affine(row) for row in L), r)
        if kernel is None:
            raise ArithmeticError("homogeneous test characters are inconsistent")
        cancellation = next(v for v in kernel[1] if (ell & v).bit_count() & 1)
        witness.update(compatible=False, cancellation_coordinates=cancellation)
        return _zero_chart(), witness
    eta, combinations, rank = compatible
    images = affine_images(chart.n, complement)
    restricted_phase = substitute(chart.phase, list(images))
    restricted_tests = tuple(substitute(q, list(images)) for q in tests)
    output_phase = add(restricted_phase, *(restricted_tests[i] for i in bits(eta)))
    output_tests = tuple(add(*(restricted_tests[i] for i in bits(v))) for v in combinations)
    scalar = 1 << (r - rank)
    output = QuadraticConstraintChart(len(complement), output_phase, output_tests,
                                      Fraction(chart.kappa) * scalar)
    output.validate()
    witness.update(compatible=True, eta=eta, surviving_combinations=combinations,
                   character_rank=rank, scalar_factor=scalar, images=images)
    return output, witness


@dataclass(frozen=True)
class ConstraintStep:
    kind: str
    before: QuadraticConstraintChart
    after: QuadraticConstraintChart
    witness: dict


@dataclass(frozen=True)
class SaturationCertificate:
    source: QuadraticConstraintChart
    reduced: QuadraticConstraintChart
    steps: tuple[ConstraintStep, ...]


def saturate(chart: QuadraticConstraintChart) -> SaturationCertificate:
    """Alternate linear-test-span affine propagation and joint-radical quotients.

    Each productive affine/radical step lowers the dimension.  Row normalization
    adds at most one polynomial event per round.  This is not logical closure of
    arbitrary quadratic equations; an unsatisfiable system can remain residual.
    """
    chart.validate()
    current = chart
    steps = []
    for _ in range(chart.n + 2):
        if current.kappa == 0:
            return SaturationCertificate(chart, current, tuple(steps))
        normalized, witness = _normalize(current)
        if normalized != current:
            steps.append(ConstraintStep("test_span_basis", current, normalized, witness))
            current = normalized
        if current.kappa == 0:
            return SaturationCertificate(chart, current, tuple(steps))
        candidate = _affine_step(current)
        kind = "affine_consequence_restriction"
        if candidate is None:
            candidate = joint_radical_step(current)
            kind = "joint_radical_quotient"
        if candidate is None:
            return SaturationCertificate(chart, current, tuple(steps))
        out, witness = candidate
        if out.kappa != 0 and out.n >= current.n:
            raise ArithmeticError("a productive closure step did not lower dimension")
        steps.append(ConstraintStep(kind, current, out, witness))
        current = out
    raise ArithmeticError("quadratic closure exceeded its dimension-decrease bound")


def verify_saturation(certificate: SaturationCertificate) -> bool:
    if saturate(certificate.source) != certificate:
        raise ValueError("quadratic closure certificate does not replay")
    return True


def _top_basis(tests: tuple[Poly, ...]) -> tuple[Poly, ...]:
    rows, _ = _constraint_basis(tuple(frozenset(m for m in q if m.bit_count() == 2) for q in tests))
    return rows


def rank_two_failure_witness(chart: QuadraticConstraintChart) -> dict | None:
    """Return an explicit rank-at-least-four polarization in the test span.

    None means the entire polarization span has rank at most two, by the
    star/top basis-and-pair theorem. A returned witness rejects only that
    terminal condition; it is not a lower bound for other evaluation methods.
    test_combination refers to the ORIGINAL supplied constraint list.
    """
    chart.validate()
    tops = tuple(frozenset(m for m in q if m.bit_count() == 2)
                 for q in chart.constraints)
    basis, combinations = _constraint_basis(tops)
    matrices = [polarization_rows(p, chart.n) for p in basis]

    def witness(indices: tuple[int, ...]) -> dict:
        combination = 0
        for i in indices:
            combination ^= combinations[i]
        top = add(*(basis[i] for i in indices))
        rows = polarization_rows(top, chart.n)
        return {"kind": "basis" if len(indices) == 1 else "pair",
                "basis_indices": indices, "test_combination": combination,
                "quadratic_top": top, "polarization_rows": rows,
                "rank": gf2_rank(list(rows))}

    for i, rows in enumerate(matrices):
        if gf2_rank(list(rows)) >= 4:
            return witness((i,))
    for i, left in enumerate(matrices):
        for j in range(i + 1, len(matrices)):
            if gf2_rank([a ^ b for a, b in zip(left, matrices[j])]) >= 4:
                return witness((i, j))
    return None


def verify_rank_two_failure_witness(chart: QuadraticConstraintChart, witness: dict) -> bool:
    """Verify the concrete constraint combination and its high polarization rank."""
    chart.validate()
    combination = witness.get("test_combination")
    if (not isinstance(combination, int) or combination <= 0
            or combination.bit_length() > len(chart.constraints)):
        raise ValueError("failure witness has an invalid test combination")
    combined = add(*(chart.constraints[i] for i in bits(combination)))
    top = frozenset(m for m in combined if m.bit_count() == 2)
    rows = polarization_rows(top, chart.n)
    rank = gf2_rank(list(rows))
    if (rank < 4 or witness.get("rank") != rank
            or witness.get("quadratic_top") != top
            or witness.get("polarization_rows") != rows):
        raise ValueError("the claimed high-rank polarization does not verify")
    return True


def find_rank_two_slice(chart: QuadraticConstraintChart) -> tuple[tuple[int, ...], dict] | None:
    """Recognize polarization spaces entirely of rank <=2 using basis/pair tests.

    The rank-two case has a common line (star) or a three-dimensional support
    (top).  Supplied rows are subsequently verified on the complete test ANFs.
    Failure rejects only this sufficient terminal condition.
    """
    chart.validate()
    basis = _top_basis(chart.constraints)
    matrices = [polarization_rows(p, chart.n) for p in basis]
    if any(gf2_rank(list(rows)) > 2 for rows in matrices):
        return None
    for i, left in enumerate(matrices):
        for right in matrices[i + 1:]:
            if gf2_rank([a ^ b for a, b in zip(left, right)]) > 2:
                return None
    if not basis:
        return (), {"kind": "affine", "polarization_basis_size": 0, "pair_tests": 0}
    supports = [independent_vectors(rows) for rows in matrices]
    common = None
    for support in supports:
        if len(support) != 2:
            raise ArithmeticError("a nonzero rank-at-most-two alternating form has rank two")
        a, b = support
        nonzero = {a, b, a ^ b}
        common = nonzero if common is None else common & nonzero
    total_support = independent_vectors(v for support in supports for v in support)
    if common:
        rows, kind = (min(common),), "star"
    else:
        if len(total_support) != 3:
            raise ArithmeticError("rank-two polarization family violated the star/top classification")
        rows, kind = total_support[:2], "top"
    return rows, {"kind": kind, "polarization_basis_size": len(basis),
                  "pair_tests": len(basis) * (len(basis) - 1) // 2,
                  "support_basis": total_support, "slicing_rows": rows}


@dataclass(frozen=True)
class ConstraintTerminalPlan:
    chart: QuadraticConstraintChart
    route: str
    planned_branches: int
    slicing_rows: tuple[int, ...] = ()
    images: tuple[Affine, ...] | None = None
    transformed_phase: Poly | None = None
    transformed_tests: tuple[Poly, ...] | None = None
    finder: dict | None = None


def linear_slice_plan(chart: QuadraticConstraintChart, rows: Iterable[int],
                      finder: dict | None = None) -> ConstraintTerminalPlan:
    """Verify zero degree-two TEST parts on ker(P), not zero test functions."""
    chart.validate()
    rows = tuple(rows)
    images = slicing_basis(rows, chart.n)
    phase = substitute(chart.phase, list(images))
    tests = tuple(substitute(q, list(images)) for q in chart.constraints)
    selected = (1 << len(rows)) - 1
    if any(m.bit_count() == 2 and not m & selected for q in tests for m in q):
        raise ValueError("the supplied slice leaves a quadratic test on its fibers")
    return ConstraintTerminalPlan(chart, "linear_fibers", 1 << len(rows), rows,
                                  images, phase, tests, finder)


def terminal_plan(chart: QuadraticConstraintChart, *, route: str = "auto",
                   slice_rows: Iterable[int] | None = None) -> ConstraintTerminalPlan:
    if route not in ("auto", "dual", "linear"):
        raise ValueError("route must be auto, dual, or linear")
    chart.validate()
    dual = ConstraintTerminalPlan(chart, "dual", 1 << len(chart.constraints))
    if route == "dual":
        if slice_rows is not None:
            raise ValueError("supplied slices are incompatible with an explicitly dual route")
        return dual
    if slice_rows is not None:
        linear = linear_slice_plan(chart, slice_rows)
    else:
        found = find_rank_two_slice(chart)
        linear = None if found is None else linear_slice_plan(chart, found[0], found[1])
    if route == "linear":
        if linear is None:
            raise ValueError("no verified linear slice was supplied or recognized")
        return linear
    return linear if linear is not None and linear.planned_branches < dual.planned_branches else dual


def verify_terminal_plan(plan: ConstraintTerminalPlan) -> bool:
    plan.chart.validate()
    if plan.route == "dual":
        expected = ConstraintTerminalPlan(plan.chart, "dual", 1 << len(plan.chart.constraints))
    elif plan.route == "linear_fibers":
        if plan.finder is not None:
            found = find_rank_two_slice(plan.chart)
            if found is None or found != (plan.slicing_rows, plan.finder):
                raise ValueError("rank-two slice finder certificate is incorrect")
        expected = linear_slice_plan(plan.chart, plan.slicing_rows, plan.finder)
    else:
        raise ValueError("unknown constraint terminal route")
    if expected != plan:
        raise ValueError("constraint terminal plan is incorrect")
    return True


@dataclass(frozen=True)
class ConstraintBranch:
    label: int
    gauss: GaussCertificate | None
    affine_offset: int | None = None
    affine_columns: tuple[int, ...] | None = None


def _branch(plan: ConstraintTerminalPlan, label: int) -> ConstraintBranch:
    chart = plan.chart
    if plan.route == "dual":
        q = add(chart.phase, *(chart.constraints[i] for i in bits(label)))
        return ConstraintBranch(label, quadratic_gauss(q, chart.n))
    k = len(plan.slicing_rows)
    selected = tuple(range(k))
    phase = restrict_coordinates(plan.transformed_phase, chart.n, selected, label)
    tests = tuple(restrict_coordinates(q, chart.n, selected, label) for q in plan.transformed_tests)
    if any(m.bit_count() > 1 for q in tests for m in q):
        raise ArithmeticError("verified slicing produced a nonaffine test")
    equations = tuple(Affine(sum(m for m in q if m), int(0 in q)) for q in tests)
    solution = affine_solution(equations, chart.n - k)
    if solution is None:
        return ConstraintBranch(label, None)
    offset, columns, _ = solution
    images = affine_images(chart.n - k, columns, offset)
    restricted = substitute(phase, list(images))
    return ConstraintBranch(label, quadratic_gauss(restricted, len(columns)), offset, columns)


@dataclass(frozen=True)
class ConstraintEvaluation:
    status: str
    value: Fraction | None
    reason: str
    saturation: SaturationCertificate
    plan: ConstraintTerminalPlan | None
    max_branches: int
    branches: tuple[ConstraintBranch, ...]

    @property
    def gauss_calls(self) -> int:
        return sum(branch.gauss is not None for branch in self.branches)


def evaluate_constraints(chart: QuadraticConstraintChart, *, max_branches: int = 4096,
                         route: str = "auto", slice_rows: Iterable[int] | None = None) -> ConstraintEvaluation:
    """Exact result or explicit erasure; supplied slice rows use REDUCED coordinates.

    Every terminal assignment, including an inconsistent affine fiber, costs
    one branch.  The entire selected plan must fit before any branch is started.
    Structural preprocessing and verification remain separately polynomial.
    """
    if not isinstance(max_branches, int) or max_branches < 0:
        raise ValueError("max_branches must be a nonnegative integer")
    closure = saturate(chart)
    reduced = closure.reduced
    if reduced.kappa == 0:
        return ConstraintEvaluation("exact", Fraction(0), "certified_zero", closure, None, max_branches, ())
    if reduced.n == 0:
        if reduced.constraints:
            raise ArithmeticError("nonempty scalar tests survived normalization")
        value = Fraction(reduced.kappa) * (1 - 2 * int(0 in reduced.phase))
        return ConstraintEvaluation("exact", value, "scalar", closure, None, max_branches, ())
    plan = terminal_plan(reduced, route=route, slice_rows=slice_rows)
    verify_terminal_plan(plan)
    if plan.planned_branches > max_branches:
        return ConstraintEvaluation("unresolved", None, "branch_cap", closure, plan, max_branches, ())
    branches = tuple(_branch(plan, label) for label in range(plan.planned_branches))
    total = sum(0 if branch.gauss is None else branch.gauss.value for branch in branches)
    value = Fraction(reduced.kappa) * total
    if plan.route == "dual":
        value /= 1 << len(reduced.constraints)
    return ConstraintEvaluation("exact", value, plan.route, closure, plan, max_branches, branches)


def verify_constraint_evaluation(result: ConstraintEvaluation) -> bool:
    verify_saturation(result.saturation)
    chart = result.saturation.reduced
    if not isinstance(result.max_branches, int) or result.max_branches < 0:
        raise ValueError("invalid branch cap")
    if result.plan is None:
        if result.branches or result.status != "exact":
            raise ValueError("a scalar certificate cannot contain terminal branches")
        if chart.kappa == 0:
            expected = Fraction(0)
        elif chart.n == 0 and not chart.constraints:
            expected = Fraction(chart.kappa) * (1 - 2 * int(0 in chart.phase))
        else:
            raise ValueError("a non-scalar result is missing its terminal plan")
        if result.value != expected:
            raise ValueError("incorrect scalar value")
        return True
    if result.plan.chart != chart:
        raise ValueError("terminal plan does not match the closure result")
    verify_terminal_plan(result.plan)
    if result.status == "unresolved":
        if (result.value is not None or result.branches
                or result.plan.planned_branches <= result.max_branches):
            raise ValueError("unresolved status does not match the branch cap")
        return True
    if result.status != "exact" or len(result.branches) != result.plan.planned_branches:
        raise ValueError("an exact result must contain every terminal branch")
    if len(result.branches) > result.max_branches:
        raise ValueError("terminal evaluation exceeded its cap")
    for label, branch in enumerate(result.branches):
        if branch != _branch(result.plan, label):
            raise ValueError("terminal branch certificate does not replay")
    total = sum(0 if branch.gauss is None else branch.gauss.value for branch in result.branches)
    expected = Fraction(chart.kappa) * total
    if result.plan.route == "dual":
        expected /= 1 << len(chart.constraints)
    if result.value != expected:
        raise ValueError("incorrect assembled constraint sum")
    return True


def constraint_summary(result: ConstraintEvaluation) -> dict:
    source, reduced = result.saturation.source, result.saturation.reduced
    return {
        "status": result.status, "value": None if result.value is None else str(result.value),
        "reason": result.reason, "source_variables": source.n, "source_tests": len(source.constraints),
        "reduced_variables": reduced.n, "reduced_tests": len(reduced.constraints),
        "source_kappa": str(source.kappa), "reduced_kappa": str(reduced.kappa),
        "preprocessing_moves": [step.kind for step in result.saturation.steps],
        "route": None if result.plan is None else result.plan.route,
        "slice_finder": None if result.plan is None else result.plan.finder,
        "planned_branches": 0 if result.plan is None else result.plan.planned_branches,
        "used_branches": len(result.branches), "gauss_calls": result.gauss_calls,
        "branch_cap": result.max_branches,
    }
