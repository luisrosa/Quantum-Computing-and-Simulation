# Constructing tensor trains from sums of binary quadratic phases

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Proof guide](REVIEW.md) · [Bibliography](references.tex)

A rank-one matrix can hide its only nonzero entry among exponentially many zeros. We start from a signed sum of quadratic phases on affine supports. That description lets us compute the squared mass of a whole block, including cancellation between terms. We can locate a pivot one bit at a time.

## Two different certificates

| Task | What we compute | What the certificate establishes |
|---|---|---|
| [Exact conversion, §4](sections/03_exact_tensor_trains.tex) | We find original rows and columns by searching the residual. | The train meets the bond cap, or a nonsingular minor excludes every train within that cap in the supplied order. |
| [Approximate conversion, §5](sections/04_collective_approximation.tex) | We choose original columns using two- and four-copy contractions, then form the cores from overlaps. | Given the proposed cores and the selected addresses, we check the core equations and recompute the squared error bound. Stopping early only reports the residual of the spaces we tried. |

In Example 5.6 the exact middle rank is 256, yet one diagonal entry accounts for all but $255/65536$ of the squared mass. For arbitrary inputs, if the best squared rank-$r_t$ error at every cut is at most $e_t/2$, we guarantee total squared error at most $\sum_t e_t$. The returned bonds can exceed the target ranks. We count the values of the rank bounds, the input length and the tolerance bit lengths over a fixed real number field.

A single conversion with squared error at most $T=\lVert v\rVert^2>\varepsilon$ changes the law of any common finite adaptive experiment by at most $\sqrt{\varepsilon/T}$ in total variation. After conditioning on an event of true probability $p>\varepsilon/T$, the bound becomes $\sqrt{\varepsilon/(pT)}$. These estimates concern accuracy. Section 6 gives a sampling algorithm for the specified computational-basis readout.

## Reading guide

- [Section 2](sections/01_model_and_queries.tex) gives the input model and query costs. [Section 3](sections/02_recognition.tex) detects when the entire list reduces to one Gaussian.
- [Section 6](sections/05_physical_readout.tex) distinguishes a selected expectation from a normalized output law and accounts for random bits. [Appendix A](sections/A_sampling.tex) gives the two prefix sampling algorithms.
- [Section 7](sections/06_exact_hybrid.tex) switches encodings during an exact simulation. [Section 8](sections/07_implementation_scope.tex) shows why small norm losses on a sequence of changing states can still produce large error.

## Reproduce the certificates

The [two-bit comparison](../../tests/examples/check_m5.py) in §8.2 checks both scoring methods. Each stops with squared residual $1/2$, yet an explicit bond-one train achieves $13/34$ and meets the requested tolerance $2/5$.

From the repository root, run the [collective tests](../../tests/volume2/test_volume2_collective.py), [adaptive tests](../../tests/volume2/test_volume2_adaptive.py) and [observable error tests](../../tests/volume2/test_volume2_goal_residual.py).

~~~sh
python3 -B tests/examples/check_m5.py
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_collective.py'
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_adaptive.py'
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_goal_residual.py'
~~~

The [matched comparison](../../benchmarks/continuations/README.md) records measured costs. An absolute squared tolerance of 1/8 gave cap 29 and achieved bond one. With cap one and relative squared tolerance 1/8, the spiked diagonal succeeded and the flat diagonal stopped at the first cut. Section 8 relates the [residual calculation](../../code/controlled_contraction/controlled_goal_residual.py) to one chosen output.

## Check the cores independently of column selection

The [Python implementation](../../code/controlled_contraction/controlled_collective.py) uses rational arithmetic and splits the total squared tolerance evenly among the cuts. It accepts a common target rank and an optional cap on the returned bonds. The separate `WorkLedger` limits Gaussian calls and list sizes. The theorem permits a fixed real number field and different tolerances and target ranks at different cuts.

Run the following from the repository root. The masks 5 and 10 give the two products $a_1b_1$ and $a_2b_2$ in the phase of a four-bit Walsh matrix.

~~~sh
PYTHONPATH=code/controlled_contraction python3 - <<'QCS'
from fractions import Fraction
from controlled_collective import approximate_train, verify_train
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum

source = GSum(4, (BoundaryKernel(4, frozenset({5, 10})),))
for mode in (False, True):
    result = approximate_train(source, Fraction(1, 100), target_rank=4, use_trace=mode)
    assert result["status"] == "certified"
    addresses = tuple(cut["column_addresses"] for cut in result["cuts"])
    bound = verify_train(source, result["train"], addresses)
    print(mode, bound, result["work"]["gauss_calls"], result["work"]["four_copy_calls"])
QCS
~~~

Both runs return a bound of zero. The default construction uses 1,424 Gaussian calls including 1,164 four-copy calls. With `use_trace=True` the corresponding counts are 270 and 24. These counts exclude verification. The trace calculation reuses contractions of the original input at each pivot. Simplifying the residual may favor the default for other inputs.

The verifier takes no proposed residual or rank-tail estimate. It rejects inconsistent addresses or cores in the prescribed basis. For an exact one-site train or a zero approximation, pass `()` for the addresses. For general inputs compare the returned squared error bound to your requested tolerance. Resource limits can interrupt either calculation.

## Rebuild the paper

From the repository root with Python and TeX Live installed, run

~~~sh
python3 papers/build.py gaussian_tensor_trains
~~~

The checked PDF is written to **build/standalone/gaussian_tensor_trains/main.pdf**.
