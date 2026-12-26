#!/usr/bin/env python3
"""Compare complete grids with direct evaluation, then withhold selected nodes."""
import argparse
import csv
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code"))
from clifford_reconstruction import (JetResult, aliased_ghz, certify_bandwidth,
                                      cosine_family, evaluate_jet, perturbed_family,
                                      reconstruct, reconstruct_circuit)
from weighted_quadratic.certificate_rationals import encode_rational

ETA = F(1, 1 << 24)


def withheld_examples():
    """Both reconstruction modes get identical retained jets. Charge all 16 attempts."""
    keep_ghz = [0, 1, 3, 4, 6, 8, 9, 11, 15]
    eta, zeta = F(1, 1 << 52), F(1, 1 << 80)
    for name, circuit, keep, order, sign in (
            ("ghz_plus", aliased_ghz(1), keep_ghz, 1, 1),
            ("ghz_minus", aliased_ghz(-1), keep_ghz, 1, -1),
            ("shifted_phase", cosine_family(1, phase_pi=F(1, 16)), [3, 4, 5, 6, 7], 0, 1)):
        degree = certify_bandwidth(circuit).degree
        started = time.perf_counter()
        full = [evaluate_jet(circuit, F(2*j+1, 16), order, 0, degree, eta) for j in range(16)]
        if not all(j.ok for j in full):
            raise AssertionError("expected all nodes to be available before withholding")
        data = [j if k in keep else JetResult("erasure", j.anchor_pi, order, degree)
                for k, j in enumerate(full)]
        default = reconstruct(degree, data, order, zeta=zeta)
        tested = reconstruct(degree, data, order, zeta=zeta, residual_bits=192)
        if default.status != "erasure" or tested.sign != sign:
            raise AssertionError((name, default.status, tested.as_dict()))
        cert = tested.certificate
        yield {
            "family": name, "qubits": circuit.n, "cap": 0, "degree": degree,
            "attempted": 16, "available_before_withholding": len(full), "retained_indices": keep,
            "order": order, "eta": encode_rational(eta), "zeta": encode_rational(zeta),
            "default_status": default.status, "default_reason": default.reason,
            "attempted_bits": cert["attempted_bits"], "residual_bound": cert["residual_bound"],
            "data_error_multiplier": cert["data_error_multiplier"], "sign": tested.sign,
            "interval_lo": encode_rational(tested.interval.lo),
            "interval_hi": encode_rational(tested.interval.hi),
            "radius": encode_rational(tested.interval.radius),
            "created_terms": sum(j.stats["total_created_terms"] for j in full),
            "amplitude_evaluations": sum(j.stats["total_amplitude_evaluations"] for j in full),
            "elapsed_seconds": time.perf_counter()-started,
        }


def cases():
    for pairs in (1, 4, 16, 32):
        for perturbed in (0, 1):
            circuit = (perturbed_family(pairs, {0: F(1, 7)}, 4)
                       if perturbed else cosine_family(pairs))
            yield "original", circuit, pairs, perturbed, 2 * perturbed + 1, None, None
    yield "shifted_phase", cosine_family(32, phase_pi=F(1, 16)), 32, 0, 0, 16, 1
    yield "ghz_plus", aliased_ghz(1), None, None, 0, 16, 4
    yield "ghz_minus", aliased_ghz(-1), None, None, 0, 16, 4


def run(family, circuit, pairs, perturbed, cap, nodes, fallback_cap, order):
    started = time.perf_counter()
    result, jets = reconstruct_circuit(circuit, nodes=nodes, order=order, cap=cap,
                                       eta=ETA, zeta=ETA)
    elapsed = time.perf_counter() - started
    expected_sign = -1 if family == "ghz_minus" else 1
    expected_erasure = family.startswith("ghz") and order == 0
    if (result.status != ("erasure" if expected_erasure else "ok")
            or result.erasures or (not expected_erasure and result.sign != expected_sign)):
        raise AssertionError((family, pairs, perturbed, order, result.as_dict()))
    bandwidth = result.certificate["bandwidth"]
    record = {
        "family": family, "pairs": pairs, "qubits": circuit.n, "rotations": circuit.rotations,
        "perturbed_pairs": perturbed, "order": order, "nodes": len(jets), "cap": cap,
        "raw_degree": bandwidth["raw_degree"], "effective_degree": bandwidth["degree"],
        "erasures": result.erasures, "status": result.status, "reason": result.reason, "sign": result.sign,
        "created_terms": sum(x.stats["total_created_terms"] for x in jets),
        "max_live_terms": max(x.stats["max_live_terms"] for x in jets),
        "amplitude_evaluations": sum(x.stats["total_amplitude_evaluations"] for x in jets),
        "interval_lo": encode_rational(result.interval.lo) if result.interval else None,
        "interval_hi": encode_rational(result.interval.hi) if result.interval else None,
        "radius": encode_rational(result.interval.radius) if result.interval else None,
        "elapsed_seconds": elapsed,
    }
    # Use the achieved radius, including the reconstruction residual. A failed
    # grid has no radius, so retain the original requested input tolerance.
    requested = result.interval.radius if result.interval else ETA
    record["direct_requested_radius"] = encode_rational(requested)
    for label, anchor, k in (("direct", 0, cap), ("period", 1, cap),
                              ("fallback", 0, fallback_cap)):
        record[label + "_cap"] = k
        if k is None:
            continue
        started = time.perf_counter()
        j = evaluate_jet(circuit, anchor, order=0, cap=k,
                         degree=bandwidth["degree"], eta=requested)
        record[label + "_seconds"] = time.perf_counter() - started
        record[label + "_status"] = j.status
        record[label + "_reason"] = j.reason
        record[label + "_terms"] = j.stats["total_created_terms"]
        record[label + "_amplitudes"] = j.stats["total_amplitude_evaluations"]
        if j.ok != (family == "original" or label == "fallback"):
            raise AssertionError((family, label, j.as_dict()))
        if not j.ok:
            if "defect" not in j.reason:
                raise AssertionError(j.reason)
            continue
        target = j.intervals[0]
        if (target if expected_sign == 1 else -target).lo <= 0 or target.radius > requested:
            raise AssertionError("direct estimate did not meet the requested target")
        if result.interval:
            target.intersect(result.interval.lo, result.interval.hi)
        record[label + "_radius"] = encode_rational(target.radius)
        record[label + "_lo"] = encode_rational(target.lo)
        record[label + "_hi"] = encode_rational(target.hi)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path, help="custom JSON path, CSV alongside")
    group.add_argument("--refresh", action="store_true", help="replace tracked reference records")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    if not args.refresh:
        folder = ROOT / "build" / "benchmarks" / folder.name
    output = args.output or folder / "results.json"
    records = [run(*case, order) for case in cases() for order in (0, 1)]
    output.parent.mkdir(parents=True, exist_ok=True)
    sources = [Path(__file__).resolve(), ROOT / "code/weighted_quadratic/certificate_rationals.py",
               *sorted((ROOT / "code/clifford_reconstruction").glob("*.py"))]
    report = {
        "python": platform.python_version(), "machine": platform.machine(),
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sources},
        "eta_and_zeta": encode_rational(ETA),
        "arithmetic": "exact rational/outward dyadic",
        "comparison_scope": ("Identical folded words. Direct and pi use the original cap. "
                             "Fallback raises it explicitly. Timings include reconstruction "
                             "for grids. Work counters cover jet evaluation only."),
        "records": records,
        "simulated_erasures": list(withheld_examples()),
    }
    output.write_text(json.dumps(report, indent=2) + "\n")
    with output.with_suffix(".csv").open("w", newline="") as f:
        keys = list(dict.fromkeys(key for row in records for key in row))
        writer = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    print(json.dumps({"records": len(records), "output": str(output),
                      "grid_successes": sum(r["status"] == "ok" for r in records),
                      "direct_successes": sum(r["direct_status"] == "ok" for r in records)},
                     indent=2))


if __name__ == "__main__":
    main()
