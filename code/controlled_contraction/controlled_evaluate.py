#!/usr/bin/env python3
"""Small exact portfolio for explicit H, Z, CZ, CCZ circuits and cubic charts.

evaluate_circuit compiles the supplied circuit, applies simplify_with_overlap,
then tries a verified common-line plan and the component coordinate plan.
Every result is exact or explicitly unresolved; no branch list is truncated.

max_branches is a TOTAL evaluation budget shared by both residual routes.
The two route caps further limit their allocations.  Each completed branch
certificate is replayed once for verification; that additional Gauss work is
reported separately.  Polynomial planning/preprocessing is not a branch call.
Run without python -O because the unchanged core uses assertion invariants.

Example:
    result = evaluate_circuit(3, [("H", 0), ("CCZ", 0, 1, 2)], parity=1)
    if result.status == "exact":
        print(result.value, result.terminal_route)
    else:
        print(result.residual, result.work_summary())

For caller-supplied full-Hadamard layer phases, use the separate
controlled_layered.evaluate_layered API with its node and edge caps.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Iterable

from controlled_cubic import Chart, compile_circuit
from controlled_overlap import simplify_with_overlap
from controlled_residual import (
    ResidualEvaluation, build_common_line_plan, build_plan, evaluate_residual,
    evaluation_summary, expanded_phase, verify_evaluation,
)


@dataclass(frozen=True)
class CircuitInput:
    n_wires: int
    gates: tuple[tuple, ...]
    parity: int
    input_bits: int = 0


@dataclass(frozen=True)
class RouteAttempt:
    route: str
    status: str
    allocated_branches: int
    evaluation: ResidualEvaluation | None

    @property
    def used_branches(self) -> int:
        return 0 if self.evaluation is None else self.evaluation.used_branches


@dataclass(frozen=True)
class EvaluationResult:
    status: str
    value: Fraction | None
    terminal_route: str | None
    source: Chart
    residual: Chart
    preprocessing_ledger: tuple[dict, ...]
    attempts: tuple[RouteAttempt, ...]
    max_branches: int
    common_line_cap: int
    coordinate_cap: int
    terminal_certificates_verified: bool
    circuit: CircuitInput | None = None
    compilation: dict | None = None

    def work_summary(self) -> dict:
        used = sum(attempt.used_branches for attempt in self.attempts)
        return {
            "preprocessing_moves": len(self.preprocessing_ledger),
            "evaluation_gauss_calls": used,
            "certificate_replay_gauss_calls": used,
            "total_gauss_calls_including_verification": 2 * used,
            "total_evaluation_branch_cap": self.max_branches,
            "common_line_route_cap": self.common_line_cap,
            "coordinate_route_cap": self.coordinate_cap,
            "polynomial_planning_charged_separately": True,
        }


def _require_runtime() -> None:
    if not __debug__:
        raise RuntimeError("run without python -O: the unchanged core uses assertion invariants")


def _cap(value: int, name: str) -> None:
    if not isinstance(value, int) or value < 0:
        raise ValueError(name + " must be a nonnegative integer")


def _scalar_value(chart: Chart) -> Fraction:
    if chart.kappa == 0:
        return Fraction(0)
    if chart.n != 0:
        raise ValueError("the residual is not scalar")
    phase = expanded_phase(chart)
    return Fraction(chart.kappa) * (1 - 2 * int(0 in phase))


def evaluate_chart(chart: Chart, *, max_branches: int = 4096,
                   common_line_cap: int = 64, coordinate_cap: int = 4096) -> EvaluationResult:
    """Enhanced polynomial preprocessing followed by two explicitly capped routes.

    Successful and partial residual certificates are checked before returning.
    Work spent by an unsuccessful common-line attempt reduces the remaining
    coordinate budget; repeated work is never silently reset or omitted.
    """
    _require_runtime()
    for value, name in ((max_branches, "max_branches"),
                        (common_line_cap, "common_line_cap"),
                        (coordinate_cap, "coordinate_cap")):
        _cap(value, name)
    expanded_phase(chart)  # Explicit validation, including exact coefficient type.
    residual, ledger = simplify_with_overlap(chart)
    attempts = []

    def finish(status, value, route):
        return EvaluationResult(status, value, route, chart, residual, tuple(ledger),
                                tuple(attempts), max_branches, common_line_cap,
                                coordinate_cap, True)

    if residual.kappa == 0 or residual.n == 0:
        return finish("exact", _scalar_value(residual), "preprocessor_scalar")
    remaining = max_branches
    common = build_common_line_plan(residual)
    if common is None:
        attempts.append(RouteAttempt("common_line", "not_applicable", 0, None))
    else:
        allocation = min(common_line_cap, remaining)
        result = evaluate_residual(residual, plan=common, max_branches=allocation)
        verify_evaluation(residual, result)
        attempts.append(RouteAttempt("common_line", result.status, allocation, result))
        remaining -= result.used_branches
        if result.status == "exact":
            return finish("exact", result.value, "common_line")
    allocation = min(coordinate_cap, remaining)
    result = evaluate_residual(residual, plan=build_plan(residual), max_branches=allocation)
    verify_evaluation(residual, result)
    attempts.append(RouteAttempt("component_coordinates", result.status, allocation, result))
    if result.status == "exact":
        return finish("exact", result.value, "component_coordinates")
    return finish("unresolved", None, None)


def _circuit_input(n_wires: int, gates: Iterable[tuple], parity: int,
                   input_bits: int) -> CircuitInput:
    if not isinstance(n_wires, int) or n_wires < 0:
        raise ValueError("n_wires must be a nonnegative integer")
    if (not isinstance(parity, int) or not 0 <= parity < 1 << n_wires
            or not isinstance(input_bits, int) or not 0 <= input_bits < 1 << n_wires):
        raise ValueError("input and parity must be n_wires-bit masks")
    normalized = tuple(tuple(gate) for gate in gates)
    arities = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    for gate in normalized:
        if not gate or gate[0] not in arities or len(gate) != arities[gate[0]] + 1:
            raise ValueError("only explicit H, Z, CZ, CCZ gates of the correct arity are supported")
        wires = gate[1:]
        if (any(not isinstance(wire, int) or not 0 <= wire < n_wires for wire in wires)
                or len(set(wires)) != len(wires)):
            raise ValueError("gate wires must be distinct indices in the register")
    return CircuitInput(n_wires, normalized, parity, input_bits)


def evaluate_circuit(n_wires: int, gates: Iterable[tuple], parity: int,
                     input_bits: int = 0, *, max_branches: int = 4096,
                     common_line_cap: int = 64, coordinate_cap: int = 4096) -> EvaluationResult:
    """Return an exact selected output Z parity, or an explicit unresolved chart.

    gates are chronological and input_bits specifies a computational basis input.
    The returned provenance retains that input, compilation metadata, the full
    preprocessing ledger, all attempted plans, and terminal work certificates.
    """
    _require_runtime()
    source = _circuit_input(n_wires, gates, parity, input_bits)
    chart, metadata = compile_circuit(source.n_wires, list(source.gates),
                                      source.parity, source.input_bits)
    result = evaluate_chart(chart, max_branches=max_branches,
                            common_line_cap=common_line_cap, coordinate_cap=coordinate_cap)
    return replace(result, circuit=source, compilation=metadata)


def verify_result(result: EvaluationResult) -> dict:
    """Replay an integrated result against its source; return additional work.

    This optional outside verification repeats compilation/preprocessing and all
    listed terminal branches.  Its extra work is reported here and is separate
    from the producer's already-recorded certificate verification.
    """
    _require_runtime()
    expanded_phase(result.source)
    if result.circuit is not None:
        c = result.circuit
        source = _circuit_input(c.n_wires, c.gates, c.parity, c.input_bits)
        chart, metadata = compile_circuit(source.n_wires, list(source.gates),
                                          source.parity, source.input_bits)
        if chart != result.source or metadata != result.compilation:
            raise ValueError("source circuit or compilation metadata does not match")
    residual, ledger = simplify_with_overlap(result.source)
    if residual != result.residual or tuple(ledger) != result.preprocessing_ledger:
        raise ValueError("preprocessing provenance does not replay")
    scalar = residual.kappa == 0 or residual.n == 0
    names = tuple(attempt.route for attempt in result.attempts)
    if scalar:
        if names or result.status != "exact" or result.terminal_route != "preprocessor_scalar":
            raise ValueError("scalar preprocessing must terminate without residual attempts")
    else:
        expected_names = (("common_line",) if result.attempts and result.attempts[0].status == "exact"
                          else ("common_line", "component_coordinates"))
        if names != expected_names:
            raise ValueError("portfolio route order or stopping provenance is incorrect")
    for cap, name in ((result.max_branches, "max_branches"),
                      (result.common_line_cap, "common_line_cap"),
                      (result.coordinate_cap, "coordinate_cap")):
        _cap(cap, name)
    used = 0
    successful = []
    for attempt in result.attempts:
        if attempt.route not in ("common_line", "component_coordinates"):
            raise ValueError("unknown terminal route")
        route_cap = result.common_line_cap if attempt.route == "common_line" else result.coordinate_cap
        if attempt.evaluation is None:
            if (attempt.status != "not_applicable" or attempt.route != "common_line"
                    or attempt.allocated_branches != 0 or build_common_line_plan(residual) is not None):
                raise ValueError("unsupported non-applicable route claim")
            continue
        if (attempt.allocated_branches != min(route_cap, result.max_branches - used)
                or attempt.evaluation.max_branches != attempt.allocated_branches
                or attempt.status != attempt.evaluation.status):
            raise ValueError("route allocation or outcome does not match its ledger")
        expected_plan = (build_common_line_plan(residual) if attempt.route == "common_line"
                         else build_plan(residual))
        if attempt.evaluation.plan != expected_plan:
            raise ValueError("terminal plan does not match its claimed route")
        verify_evaluation(residual, attempt.evaluation)
        used += attempt.used_branches
        if attempt.status == "exact":
            successful.append(attempt)
    if used > result.max_branches:
        raise ValueError("portfolio exceeded its total branch budget")
    if result.status == "exact":
        if result.terminal_route == "preprocessor_scalar":
            if result.attempts or result.value != _scalar_value(residual):
                raise ValueError("incorrect scalar terminal")
        elif (not successful or result.terminal_route != successful[-1].route
              or result.value != successful[-1].evaluation.value):
            raise ValueError("exact result lacks its matching terminal certificate")
    elif result.status == "unresolved":
        if result.value is not None or result.terminal_route is not None or successful:
            raise ValueError("unresolved status is inconsistent with the certificates")
    else:
        raise ValueError("unknown portfolio status")
    return {"verified": True, "additional_gauss_calls": used,
            "preprocessing_replays": 1, "compilation_replays": int(result.circuit is not None)}


def result_summary(result: EvaluationResult) -> dict:
    """Compact JSON-ready outcome, route provenance, and charged work."""
    return {
        "status": result.status, "value": None if result.value is None else str(result.value),
        "terminal_route": result.terminal_route,
        "source_variables": result.source.n, "source_factors": len(result.source.factors),
        "residual_variables": result.residual.n, "residual_factors": len(result.residual.factors),
        "terminal_certificates_verified": result.terminal_certificates_verified,
        "compilation": result.compilation, "work": result.work_summary(),
        "attempts": [{"route": a.route, "status": a.status,
                       "allocated_branches": a.allocated_branches,
                       "certificate": None if a.evaluation is None else evaluation_summary(a.evaluation)}
                      for a in result.attempts],
    }
