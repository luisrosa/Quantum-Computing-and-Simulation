"""Reproduce M5's Walsh example and test what an approximate stop means.

Run from the Quantum-Computing-and-Simulation repository root with
    python3 -B tests/examples/check_m5.py
Both cases use the conversion algorithms. The second compares the chosen
column space to an explicit, independently checked rational rank-one fit.
"""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.dont_write_bytecode = True
if not Path("code/controlled_contraction").is_dir():
    raise SystemExit("Run from the Quantum-Computing-and-Simulation root.")
sys.path.insert(0, str(Path("code/controlled_contraction").resolve()))
from controlled_collective import approximate_train, verify_train
from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum, TT


def walsh():
    # Section 8.1. The phase is a1*b1 + a2*b2 on four ordered bits.
    source = GSum(4, (BoundaryKernel(4, frozenset({5, 10})),))
    for trace, expected in ((False, (1424, 1164)), (True, (270, 24))):
        result = approximate_train(source, F(1, 100), target_rank=4, use_trace=trace)
        if result["status"] != "certified":
            raise AssertionError(result["status"])
        addresses = tuple(cut["column_addresses"] for cut in result["cuts"])
        train = result["train"]
        bound = verify_train(source, train, addresses)
        counts = (result["work"]["gauss_calls"], result["work"]["four_copy_calls"])
        if counts != expected or bound != 0:
            raise AssertionError((trace, counts, bound))
        if any(source.value(x) != train.value(x) for x in range(16)):
            raise AssertionError("Walsh entry mismatch")
        print(f"Walsh trace={trace}  calls={counts[0]}  four-copy={counts[1]}"
              f"  verified loss={bound}")


def stop_with_feasible_alternative():
    # The low bit is row a. The high bit is column b.
    # V(a,b) = 1 - 1_{a=1,b=0} has rows (1,1) and (0,1).
    source = GSum(2, (BoundaryKernel(2),
                      BoundaryKernel(2, support=(Affine(1, 1), Affine(2, 0)), kappa=-1)))
    tolerance = F(2, 5)
    for trace in (False, True):
        result = approximate_train(source, tolerance, target_rank=1,
                                   max_rank=1, use_trace=trace)
        cut = result["cuts"][0]
        if (result["status"] != "rank_cap_exhausted" or result["cut"] != 1
                or cut["column_addresses"] != (1,) or cut["error_squared"] != F(1, 2)):
            raise AssertionError("Unexpected column search result")
        print(f"Two bits trace={trace}  {result['status']}  squared loss={cut['error_squared']}")

    # An independent rank-one train equals (5,3)^T (5,8)/34.
    # This space is not spanned by either original column.
    train = TT(((((5,),), ((3,),)), (((F(5,34),),), ((F(8,34),),))))
    loss = sum((source.value(x) - train.value(x))**2 for x in range(4))
    if len(train.cores[0][0][0]) != 1 or not (loss == F(13, 34) < tolerance):
        raise AssertionError("Rank-one comparison failed")
    print(f"Alternative bond-one train squared loss={loss} < {tolerance} < 1/2")
    # V V^T has characteristic polynomial x^2 - 3x + 1. Its smaller
    # eigenvalue (3-sqrt(5))/2 exceeds tolerance/2 = 1/5. Theorem 5.4's
    # sufficient premise fails. Its conclusion allows larger bond sizes.


if __name__ == "__main__":
    walsh()
    stop_with_feasible_alternative()
