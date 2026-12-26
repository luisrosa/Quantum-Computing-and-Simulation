"""Reproducible scaling checks for the declared separated rank-three family.

Run from the repository root with python3 benchmarks/affine_cancellation/run_scaling.py
The finder receives only the ANF phase and affine endpoints; no block
annotations or cancellation matrices are supplied to it. Timings describe
this implementation and machine, not an asymptotic complexity proof.
"""

from __future__ import annotations

import argparse
import csv
import json
import platform
import sys
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "affine_cancellation"))

from cancellation import (  # noqa: E402
    common_cubic_radical,
    evaluate_terminal_parity,
    rank_three_block_family,
    reduce_separated_blocks,
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, nargs="+", default=[1, 2, 4, 8, 16])
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    rows = []
    for blocks in args.blocks:
        history = rank_three_block_family(blocks)
        started = perf_counter()
        radical_dimension = common_cubic_radical(history.phase).dimension
        radical_seconds = perf_counter() - started
        started = perf_counter()
        result = reduce_separated_blocks(history)
        reduction_seconds = perf_counter() - started
        target = (1 << (3 * blocks)) - 1
        exact = evaluate_terminal_parity(result.history, target)
        assert radical_dimension == 0
        assert len(result.reductions) == blocks
        assert all(step.rank == 3 and step.rank_on_kernel == 0 for step in result.reductions)
        assert result.history.phase.n == 0
        assert result.history.kernel.dimension == 0
        assert exact == 1
        rows.append({
            "blocks": blocks,
            "history_dimension": history.phase.n,
            "hidden_dimension": history.kernel.dimension,
            "anf_monomials": len(history.phase.monomials),
            "common_cubic_radical_dimension": radical_dimension,
            "found_verified_moves": len(result.reductions),
            "terminal_history_dimension": result.history.phase.n,
            "terminal_hidden_dimension": result.history.kernel.dimension,
            "terminal_parity": str(exact),
            "radical_seconds": radical_seconds,
            "find_verify_reduce_seconds": reduction_seconds,
        })
        print(json.dumps(rows[-1]), flush=True)
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "scaling.csv").open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (args.output / "scaling.json").write_text(json.dumps({
        "schema_version": 1,
        "experiment": "separated rank-three cores; unannotated ANF component recognition",
        "python": platform.python_version(),
        "platform": platform.platform(),
        "command": "python benchmarks/affine_cancellation/run_scaling.py",
        "claims": [
            "Each displayed instance has zero common cubic radical.",
            "The restricted syntactic finder discovers and verifies all block cancellations.",
            "No full-history enumeration is used by generation, recognition, quotient construction, or final readout.",
        ],
        "nonclaims": [
            "No complete rank-two or rank-three search is implemented.",
            "These constructed examples do not benchmark against all existing path-sum or circuit simplifiers.",
            "Finite timings do not establish novelty or an asymptotic bound.",
        ],
        "rows": rows,
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
