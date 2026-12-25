#!/usr/bin/env python3
"""Reproducible parameter/work records for the manuscript's explicit families.

No dense states and no competing simulator are used by this benchmark.  Times
are local observations, not an asserted comparison against another algorithm.
"""
import argparse
import csv
import hashlib
from fractions import Fraction as F
import json
from pathlib import Path
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code"))
from clifford_reconstruction.evaluator import cosine_family, perturbed_family
from clifford_reconstruction.reconstruction import reconstruct_circuit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "results.json")
    args = parser.parse_args()
    records = []
    for pairs in (1, 4, 16, 32):
        for perturbed in (0, 1):
            for order in (0, 1):
                basis = 4 if perturbed else 0
                circuit = (perturbed_family(pairs, {0: F(1, 7)}, basis)
                           if perturbed else cosine_family(pairs))
                started = time.perf_counter()
                result, jets = reconstruct_circuit(circuit, order=order,
                                                  cap=2 * perturbed + 1,
                                                  eta=F(1, 1 << 24), zeta=F(1, 1 << 24))
                elapsed = time.perf_counter() - started
                if result.status != "ok" or result.sign != 1:
                    raise AssertionError((pairs, perturbed, order, result.as_dict()))
                bandwidth = result.certificate["bandwidth"]
                records.append({
                    "pairs": pairs, "qubits": circuit.n, "rotations": circuit.rotations,
                    "perturbed_pairs": perturbed, "order": order, "nodes": len(jets),
                    "cap": 2 * perturbed + 1, "raw_degree": bandwidth["raw_degree"],
                    "effective_degree": bandwidth["degree"],
                    "erasures": result.erasures, "status": result.status,
                    "created_terms": sum(x.stats["total_created_terms"] for x in jets),
                    "max_live_terms": max(x.stats["max_live_terms"] for x in jets),
                    "amplitude_evaluations": sum(x.stats["amplitude_evaluations"] for x in jets),
                    "interval_lo": str(result.interval.lo), "interval_hi": str(result.interval.hi),
                    "radius": str(result.interval.radius), "elapsed_seconds": elapsed,
                })
    args.output.parent.mkdir(parents=True, exist_ok=True)
    source_hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                     for p in sorted((ROOT / "code" / "clifford_reconstruction").glob("*.py"))}
    args.output.write_text(json.dumps({"python": platform.python_version(),
                                      "machine": platform.machine(),
                                      "source_sha256": source_hashes,
                                      "arithmetic": "exact rational/outward dyadic",
                                      "comparison_scope": "family parameter and work scaling only",
                                      "records": records}, indent=2) + "\n")
    with args.output.with_suffix(".csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
    print(json.dumps({"records": len(records), "output": str(args.output),
                      "max_qubits": max(x["qubits"] for x in records),
                      "all_certified": True}, indent=2))


if __name__ == "__main__":
    main()
