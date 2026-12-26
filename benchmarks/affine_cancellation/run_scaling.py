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
import random
import sys
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "affine_cancellation"))

from cancellation import (  # noqa: E402
    History,
    common_cubic_radical,
    evaluate_terminal_parity,
    rank_three_block_family,
    reduce_separated_blocks,
)


def permuted_core(blocks: int, seed: int) -> tuple[History, list[int]]:
    """Shuffle all coordinates together, transporting the endpoint rows too."""
    original = rank_three_block_family(blocks)
    order = list(range(original.phase.n))
    random.Random(seed).shuffle(order)
    columns = [1 << i for i in order]
    rows = tuple(sum(int(bool(row & col)) << j for j, col in enumerate(columns))
                 for row in original.endpoint_rows)
    return History(original.phase.substitute_affine(0, columns), rows,
                   original.endpoint_offset), order


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, nargs="+", default=[1, 2, 4, 8, 16])
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--output", type=Path, default=ROOT / "build/benchmarks/affine_cancellation")
    target.add_argument("--refresh", action="store_true", help="replace the tracked reference run")
    args = parser.parse_args()
    if min(args.blocks) < 1:
        parser.error("block counts must be positive")
    reference = Path(__file__).resolve().parent
    if args.refresh:
        args.output = reference
    elif args.output.resolve() == reference:
        parser.error("use --refresh to overwrite the tracked reference run")
    rows = []
    orders = {}
    for blocks in args.blocks:
        seed = 20261225 + blocks
        history, order = permuted_core(blocks, seed)
        orders[str(blocks)] = order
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
            "permutation_seed": seed,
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
    print(f"Writing results to {args.output}")
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "scaling.csv").open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (args.output / "scaling.json").write_text(json.dumps({
        "schema_version": 2,
        "experiment": "permuted separated rank-three cores with unannotated ANF component recognition",
        "permutation_convention": "By block count, list original bit indices in new coordinate order.",
        "permutations": orders,
        "python": platform.python_version(),
        "platform": platform.platform(),
        "command": " ".join(["python3", "benchmarks/affine_cancellation/run_scaling.py",
                             "--blocks", *map(str, args.blocks)] + (["--refresh"] if args.refresh else [])),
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
