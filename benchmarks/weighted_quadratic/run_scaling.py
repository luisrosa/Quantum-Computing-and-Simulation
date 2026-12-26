"""Reproducible structural scaling checks; no competing-simulator claim.

Run from the repository root with python3 benchmarks/weighted_quadratic/run_scaling.py
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import hashlib
import json
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "code" / d) for d in ("weighted_quadratic", "controlled_contraction")]
from controlled_cubic import Affine
from controlled_trellis import WeightedGaussianChart
from prefix_suffix import evaluate_cut
from certificate_rationals import encode_rational
from algebra import C8, ONE, I, Phase
from algorithms import Block, ProductSum, Factor, WeightedSum, exact_product, approximate_product, recursive_packing


def timed(name, n, call, expected):
    start = time.perf_counter()
    result = call()
    seconds = time.perf_counter() - start
    if not (result.value - expected).abs_le(result.error_bound):
        raise AssertionError((name, n, result))
    return {"family": name, "variables": n, "domain_size": f"2^{n}", "seconds": round(seconds, 6),
            "value": [encode_rational(x) for x in result.value.a], "exact": result.exact,
            "error_bound": encode_rational(result.error_bound), "certificate": result.certificate, "stats": result.stats}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path, help="custom JSON path")
    group.add_argument("--refresh", action="store_true", help="replace tracked reference records")
    args = parser.parse_args()
    rows = []
    for n in (8, 16, 32, 64, 128):
        blocks = (Block((F(1, 2), F(1, 2))),) * n
        dense_phase = Phase(n, 0, (1,) * n, tuple(((1 << n) - 1) ^ ((1 << (j + 1)) - 1) for j in range(n)))
        dense = ProductSum(dense_phase, blocks)
        rows.append(timed("dense_rank_one", n, lambda: exact_product(dense), (ONE + I) / 2))
        matching_phase = Phase(n, 0, (0,) * n, tuple((1 << (j + 1)) if j % 2 == 0 else 0 for j in range(n)))
        matching = ProductSum(matching_phase, blocks)
        rows.append(timed("matching_cancellation", n, lambda: approximate_product(matching, 1, regime="full"), C8(F(1, 1 << (n // 2)))))
        star = WeightedSum(Phase.zero(n), tuple(Factor((1, 1 << j), (1, 1, 1, 0)) for j in range(1, n)), C8(F(1, 1 << n)))
        rows.append(timed("overlapping_star", n, lambda: recursive_packing(star, 2, 1), C8(F(1, 2) + F(1, 1 << n))))
    switch_rows = []
    eps = F(1, 1024)
    for b in (8, 64, 256):
        chart = WeightedGaussianChart((1, 1, 1), frozenset({3, 5}), (Affine(6, 1),),
            ((1, 1-F(1, 2**b)), (F(1, 2),)*2, (F(1, 2),)*2), 2**b)
        for t in (0, 1, 3):
            row = timed("signed_merge", 3,
                        lambda: evaluate_cut(chart, t, eps, regime="full"), ONE / 2)
            row.update(b=b, cut=t, epsilon=encode_rational(eps))
            switch_rows.append(row)
    controls = ROOT / "code/controlled_contraction"
    sources = [Path(__file__).resolve(), *sorted((ROOT / "code/weighted_quadratic").glob("*.py")),
               *(controls / name for name in ("controlled_trellis.py", "controlled_cubic.py",
                                                "controlled_layered.py"))]
    report = {"python": platform.python_version(), "machine": platform.machine(),
              "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in sources},
              "field": "Q(zeta_8), exact rational coordinates",
              "purpose": "Analytic checks and structural work. Timings include the evaluator, "
                         "exclude data generation and validation, and depend on the host.",
              "rows": rows, "switch_rows": switch_rows}
    folder = Path(__file__).resolve().parent
    if not args.refresh:
        folder = ROOT / "build" / "benchmarks" / folder.name
    target = args.output or folder / "scaling_results.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"rows": len(rows), "switch_rows": len(switch_rows),
                      "output": str(target)}, indent=2))


if __name__ == "__main__":
    main()
