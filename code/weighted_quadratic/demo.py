"""Small executable examples of the independent-block and packing interfaces."""
from fractions import Fraction as F
import json

from certificate_rationals import encode_rational
from algebra import C8, Phase
from algorithms import Block, ProductSum, Factor, WeightedSum, exact_product, recursive_packing


def record(result):
    return {"value_Qzeta8": [encode_rational(a) for a in result.value.a], "exact": result.exact,
            "error_bound": encode_rational(result.error_bound), "certificate": result.certificate, "stats": result.stats}


def main():
    n = 32
    phase = Phase(n, 0, (1,) * n, tuple(((1 << n) - 1) ^ ((1 << (j + 1)) - 1) for j in range(n)))
    independent = ProductSum(phase, (Block((F(1, 2), F(1, 2))),) * n)
    overlapping = WeightedSum(Phase.zero(n), tuple(Factor((1, 1 << j), (1, 1, 1, 0)) for j in range(1, n)), C8(F(1, 1 << n)))
    print(json.dumps({"dense_exact": record(exact_product(independent)),
                      "overlapping_mixed_pruning": record(recursive_packing(overlapping, 2, 1))}, indent=2))


if __name__ == "__main__":
    main()
