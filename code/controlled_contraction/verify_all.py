#!/usr/bin/env python3
"""Run each existing deterministic check suite once and check the integrated API.

Usage: python verify_all.py --output-dir verification_reports
Only concise pass/fail lines go to stdout; complete reports are written under
the chosen directory.  The original family policy is unchanged; its reports
are regenerated under the chosen directory.
Standard library only.  Run without python -O.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path

import controlled_cubic as core
import controlled_family as family
import controlled_overlap as overlap
import controlled_layered as layered
import controlled_residual_checks as residual_checks
import controlled_constraints_checks as constraints_checks
import controlled_constraint_quotient as constraint_quotient
import controlled_field_transport as field_transport
import controlled_structure_checks as structure_checks
import controlled_transport_network_checks as transport_network_checks
import controlled_frame_search_checks as frame_search_checks
import controlled_gaussian_kernels_checks as gaussian_kernels_checks
import controlled_trellis_checks as trellis_checks
import controlled_pauli_quotient_checks as pauli_quotient_checks
import controlled_circuit_frames_checks as circuit_frames_checks
import controlled_rerepresentation_checks as rerepresentation_checks
import controlled_hybrid_checks as hybrid_checks
from controlled_evaluate import evaluate_chart, evaluate_circuit, result_summary, verify_result


def integration_checks() -> dict:
    """All 64 fixed-scaffold circuits plus four small routing/cap boundary cases."""
    records = []
    for sequence in product(tuple(combinations(range(4), 3)), repeat=3):
        gates = [("H", i) for i in range(4)]
        for triple in sequence:
            gates += [("CCZ", *triple)] + [("H", i) for i in range(4)]
        result = evaluate_circuit(4, gates, 1, max_branches=32,
                                  common_line_cap=16, coordinate_cap=32)
        direct = residual_checks.independent_statevector(4, gates, 1)
        assert result.status == "exact" and result.value == direct
        assert result.terminal_certificates_verified
        labels = tuple("".join(map(str, triple)) for triple in sequence)
        historical = "residual_chart" if labels in layered.BASELINE_RESIDUAL_LAYERS else "exact_scalar"
        records.append({"layers": labels, "historical_baseline_status": historical,
                        "overlap_two_merges": sum(entry.get("move") == "overlap_two_fusion"
                                                  for entry in result.preprocessing_ledger),
                        **result_summary(result)})
    # Exercise public source/ledger replay without repeating an extra wide suite.
    replay = verify_result(result)
    A = core.Affine
    common_chart = core.Chart(5, frozenset(), ((A(1), A(2), A(4)), (A(1), A(8), A(16))), Fraction(1, 32))
    common = evaluate_chart(common_chart, max_branches=2, common_line_cap=2, coordinate_cap=2)
    assert common.status == "exact" and common.value == Fraction(5, 8)
    assert common.terminal_route == "common_line" and common.work_summary()["evaluation_gauss_calls"] == 2
    verify_result(common)
    fallback = evaluate_chart(common_chart, max_branches=2, common_line_cap=0, coordinate_cap=2)
    assert fallback.status == "exact" and fallback.value == common.value
    assert fallback.terminal_route == "component_coordinates"
    assert fallback.attempts[0].status == "unresolved" and fallback.attempts[0].used_branches == 0
    verify_result(fallback)
    disjoint = core.Chart(6, frozenset(), ((A(1), A(2), A(4)), (A(8), A(16), A(32))), Fraction(1, 64))
    exact = evaluate_chart(disjoint, max_branches=4, common_line_cap=2, coordinate_cap=4)
    assert exact.status == "exact" and exact.value == Fraction(9, 16)
    assert exact.terminal_route == "component_coordinates"
    capped = evaluate_chart(disjoint, max_branches=3, common_line_cap=2, coordinate_cap=4)
    assert capped.status == "unresolved" and capped.value is None
    assert capped.work_summary()["evaluation_gauss_calls"] == 2
    verify_result(capped)
    invalid_provenance_rejected = False
    mislabeled = replace(common, attempts=(replace(common.attempts[0], route="component_coordinates"),),
                         terminal_route="component_coordinates")
    try:
        verify_result(mislabeled)
    except ValueError:
        invalid_provenance_rejected = True
    assert invalid_provenance_rejected
    historical_residuals = sum(r["historical_baseline_status"] == "residual_chart" for r in records)
    assert historical_residuals == 12
    assert sum(r["overlap_two_merges"] for r in records) == 6
    return {
        "all_checks_passed": True, "fixed_family_instances": len(records),
        "historical_baseline_residuals": historical_residuals,
        "overlap_two_merges": sum(r["overlap_two_merges"] for r in records),
        "historical_labels_source": "Frozen original 52/64 labels from controlled_layered.BASELINE_RESIDUAL_LAYERS.",
        "terminal_routes": dict(sorted(Counter(r["terminal_route"] for r in records).items())),
        "evaluation_gauss_call_histogram": dict(sorted(Counter(r["work"]["evaluation_gauss_calls"] for r in records).items())),
        "maximum_family_evaluation_gauss_calls": max(r["work"]["evaluation_gauss_calls"] for r in records),
        "one_circuit_provenance_replay": replay,
        "invalid_route_provenance_rejected": invalid_provenance_rejected,
        "routing_boundaries": {"common_line": result_summary(common), "fallback": result_summary(fallback),
                               "disjoint_components": result_summary(exact), "global_cap": result_summary(capped)},
        "records": records,
    }


def write_report(directory: Path, filename: str, data) -> None:
    (directory / filename).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def run(output_dir: Path) -> dict:
    if not __debug__:
        raise RuntimeError("run verification without python -O")
    output_dir.mkdir(parents=True, exist_ok=True)
    reports = {}
    suites = (
        ("core", "controlled_cubic_checks.json", core.run_checks),
        ("overlap", "controlled_overlap_checks.json", overlap.run_checks),
    )
    for name, filename, operation in suites:
        write_report(output_dir, filename, operation())
        reports[name] = filename
        if name == "core":
            family.run(output_dir)  # Also compare the entire initial quadratic scaffold.
        print(name + ": passed", flush=True)
    # This existing runner writes its detailed result and example certificate.
    residual_summary = residual_checks.run(output_dir)
    write_report(output_dir, "controlled_residual_checks_summary.json", residual_summary)
    reports["residual"] = "controlled_residual_results.json"
    print("residual: passed", flush=True)
    write_report(output_dir, "controlled_layered_checks.json", layered.run_checks())
    reports["layered"] = "controlled_layered_checks.json"
    print("layered: passed", flush=True)
    integration = integration_checks()
    write_report(output_dir, "controlled_evaluate_checks.json", integration)
    reports["integration"] = "controlled_evaluate_checks.json"
    print("integration: passed", flush=True)
    constraints_summary = constraints_checks.run(output_dir)
    reports["constraints"] = "controlled_constraints_checks.json"
    print("constraints: passed", flush=True)
    for name, filename, operation in (
        ("constraint_quotient", "controlled_constraint_quotient_checks.json", constraint_quotient.run_checks),
        ("field_transport", "controlled_field_transport_checks.json", field_transport.run_checks),
        ("structure", "controlled_structure_checks.json", structure_checks.run_checks),
    ):
        write_report(output_dir, filename, operation())
        reports[name] = filename
        print(name + ": passed", flush=True)
    # This suite writes both its complete report and a certificate example.
    network_summary = transport_network_checks.run_checks(output_dir)
    write_report(output_dir, "controlled_transport_network_checks_summary.json", network_summary)
    reports["transport_network"] = "controlled_transport_network_checks.json"
    print("transport_network: passed", flush=True)
    for name, filename, operation in (
        ("frame_search", "controlled_frame_search_checks.json", frame_search_checks.run_checks),
        ("gaussian_kernels", "controlled_gaussian_kernels_checks.json", gaussian_kernels_checks.run_checks),
        ("trellis", "controlled_trellis_checks.json", trellis_checks.run_checks),
        ("pauli_quotient", "controlled_pauli_quotient_checks.json", pauli_quotient_checks.run_checks),
        ("circuit_frames", "controlled_circuit_frames_checks.json", circuit_frames_checks.run_checks),
        ("rerepresentation", "controlled_rerepresentation_checks.json", rerepresentation_checks.run_checks),
        ("hybrid", "controlled_hybrid_checks.json", hybrid_checks.run_checks),
    ):
        write_report(output_dir, filename, operation())
        reports[name] = filename
        print(name + ": passed", flush=True)
    directory = Path(__file__).resolve().parent
    sources = ["controlled_cubic.py", "controlled_family.py", "controlled_overlap.py", "controlled_residual.py",
               "controlled_residual_checks.py", "controlled_layered.py", "controlled_evaluate.py",
               "controlled_constraints.py", "controlled_constraints_checks.py",
               "controlled_constraint_quotient.py", "controlled_field_transport.py",
               "controlled_structure_checks.py", "verify_all.py",
               "controlled_transport_network.py", "controlled_transport_network_checks.py",
               "controlled_frame_search.py", "controlled_frame_search_checks.py",
               "controlled_gaussian_kernels.py", "controlled_gaussian_kernels_checks.py",
               "controlled_trellis.py", "controlled_trellis_checks.py",
               "controlled_pauli_quotient.py", "controlled_pauli_quotient_checks.py",
               "controlled_circuit_frames.py", "controlled_circuit_frames_checks.py",
               "controlled_rerepresentation.py", "controlled_rerepresentation_checks.py",
               "controlled_hybrid.py", "controlled_hybrid_checks.py"]
    assert len(reports) == 17 and len(sources) == len(set(sources)) == 29
    summary = {
        "all_checks_passed": True, "suites_run_once": list(reports), "reports": reports,
        "suite_count": len(reports), "source_files_hashed": len(sources),
        "matched_scaffold_report": "controlled_family_results.json",
        "source_sha256": {name: hashlib.sha256((directory / name).read_bytes()).hexdigest() for name in sources},
        "historical_family_labels_preserved": True,
        "constraint_check_summary": constraints_summary,
        "transport_network_check_summary": network_summary,
        "integrated_family_instances": integration["fixed_family_instances"],
        "integrated_terminal_routes": integration["terminal_routes"],
        "integrated_maximum_evaluation_gauss_calls": integration["maximum_family_evaluation_gauss_calls"],
        "final_integration_provenance_regression_passed": integration["invalid_route_provenance_rejected"],
        "scope": "Deterministic bounded checks of exact algorithms and capped outcomes; no universal efficiency claim.",
    }
    write_report(output_dir, "verification_summary.json", summary)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path,
                        default=Path(__file__).resolve().parent / "verification_reports")
    args = parser.parse_args()
    run(args.output_dir)
    print("All seventeen suites passed. Reports: " + str(args.output_dir.resolve()))
