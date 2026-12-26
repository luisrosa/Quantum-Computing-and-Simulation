"""Reproducible structural scaling checks; no competing-simulator claim.

Run from the repository root with python3 benchmarks/weighted_quadratic/run_scaling.py
"""
from pathlib import Path
from fractions import Fraction as F
import json
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "weighted_quadratic"))
from algebra import C8, ONE, I, Phase
from algorithms import Block, ProductSum, Factor, WeightedSum, exact_product, approximate_product, recursive_packing


def timed(name, n, call, expected):
    start = time.perf_counter()
    result = call()
    seconds = time.perf_counter() - start
    assert (result.value - expected).abs_le(result.error_bound)
    return {"family": name, "variables": n, "domain_size": f"2^{n}", "seconds": round(seconds, 6),
            "value": [str(x) for x in result.value.a], "exact": result.exact,
            "error_bound": str(result.error_bound), "certificate": result.certificate, "stats": result.stats}


def main():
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
    report = {"python": platform.python_version(), "field": "Q(zeta_8), exact rational coordinates",
              "purpose": "structural state counts and correctness on analytically evaluated families; timings are local observations, not simulator comparisons",
              "rows": rows}
    target = ROOT / "benchmarks" / "weighted_quadratic" / "scaling_results.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    for row in rows:
        print(row["family"], row["variables"], row["seconds"], "s", "exact" if row["exact"] else "certified additive", row["stats"])
    print("Saved", target.relative_to(ROOT))


if __name__ == "__main__":
    main()
