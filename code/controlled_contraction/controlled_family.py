#!/usr/bin/env python3
"""Controlled variation of cubic gate incidence at fixed circuit scaffold.

The default experiment exhausts 64 four-qubit, three-layer circuits. Every
layer has one CCZ, with all-qubit Hadamards before and after each diagonal
layer. Only the triples selected for CCZ vary. Input is |0000>, output is Z_0.
This is a finite diagnostic, not an asymptotic hardness experiment.
"""
import csv
import itertools
import json
from pathlib import Path

from controlled_cubic import compile_circuit, simplify, circuit_expectation_direct


def run(directory: Path) -> dict:
    m, layers, gates_per_layer, parity = 4, 3, 1, 1
    triples = list(itertools.combinations(range(m), 3))
    records = []
    initial_signature = None
    for sequence in itertools.product(triples, repeat=layers):
        gates = [("H", i) for i in range(m)]
        for triple in sequence:
            gates += [("CCZ", *triple)] + [("H", i) for i in range(m)]
        chart, meta = compile_circuit(m, gates, parity)
        signature = (chart.n, chart.q, chart.kappa, len(chart.factors), chart.mass(), tuple(meta.values()))
        if initial_signature is None:
            initial_signature = signature
        assert signature == initial_signature  # Includes the entire quadratic ANF.
        reduced, ledger = simplify(chart)
        exact = circuit_expectation_direct(m, gates, parity)
        assert reduced.exact_sum(max_n=14) == exact
        records.append({
            "layer_1": "".join(map(str, sequence[0])),
            "layer_2": "".join(map(str, sequence[1])),
            "layer_3": "".join(map(str, sequence[2])),
            "exact_expectation": str(exact),
            "residual_n": reduced.n,
            "residual_factors": len(reduced.factors),
            "residual_mass": str(reduced.mass()),
            "moves": len(ledger),
            "status": "exact_scalar" if reduced.n == 0 else "residual_chart",
        })
    with (directory / "controlled_family_results.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
    summary = {
        "qubits": m, "diagonal_layers": layers, "ccz_per_layer": gates_per_layer,
        "input": "0000", "target": "Z_0", "instances": len(records),
        "fixed": {**meta, "raw_variables": chart.n, "factors": len(chart.factors),
                  "mass": str(chart.mass()), "kappa": str(chart.kappa),
                  "quadratic_anf_masks": sorted(chart.q), "coefficient_field": "Q",
                  "table": "Walsh((-1)^(abc))", "block_dimension": 3,
                  "minimum_atom": "1/10", "minimum_parity_spread": "2/5"},
        "varied": "The three CCZ wire triples only.",
        "scalar_terminals": sum(r["status"] == "exact_scalar" for r in records),
        "residual_charts": sum(r["status"] == "residual_chart" for r in records),
        "all_exact_comparisons_passed": True,
        "interpretation": "Different reduction behavior under fixed initial conditions; no hardness inference.",
        "records": records,
    }
    (directory / "controlled_family_results.json").write_text(json.dumps(summary, indent=2) + "\n")
    return {k: v for k, v in summary.items() if k != "records"}


if __name__ == "__main__":
    print(json.dumps(run(Path(__file__).resolve().parent), indent=2))
