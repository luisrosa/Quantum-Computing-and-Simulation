# Constructing tensor trains from sums of binary quadratic phases

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Proof guide](REVIEW.md) · [Bibliography](references.tex)

A rank-one matrix can hide its only nonzero entry among exponentially many zeros. We start from a signed sum of quadratic phases on affine supports. That description lets us compute the squared mass of a whole block, including cancellation between terms. We can locate a pivot one bit at a time.

## Two different certificates

| Task | What we compute | What the certificate establishes |
|---|---|---|
| [Exact conversion, §4](sections/03_exact_tensor_trains.tex) | We find original rows and columns by searching the residual. | The train meets the bond cap, or a nonsingular minor excludes every train within that cap in the supplied order. |
| [Approximate conversion, §5](sections/04_collective_approximation.tex) | We choose original columns using two- and four-copy contractions, then form the cores from overlaps. | The selected addresses let us recompute the squared error bound. Stopping early only reports the residual of the spaces we tried. |

In Example 5.6 the exact middle rank is 256, yet one diagonal entry accounts for all but $255/65536$ of the squared mass. For arbitrary inputs, if the best squared rank-$r_t$ error at every cut is at most $e_t/2$, we guarantee total squared error at most $\sum_t e_t$. The returned bonds can exceed the target ranks. We count the values of the rank bounds, the input length and the tolerance bit lengths over a fixed real number field.

## Reading guide

- [Section 2](sections/01_model_and_queries.tex) gives the input model and query costs. [Section 3](sections/02_recognition.tex) detects when the entire list reduces to one Gaussian.
- [Section 6](sections/05_physical_readout.tex) distinguishes a selected expectation from a normalized output law and accounts for random bits. [Appendix A](sections/A_sampling.tex) gives the two prefix sampling algorithms.
- [Section 7](sections/06_exact_hybrid.tex) switches encodings during an exact simulation. [Section 8](sections/07_implementation_scope.tex) shows why small norm losses on a sequence of changing states can still produce large error.

## Reproduce the certificates

From the repository root, run the [collective tests](../../tests/volume2/test_volume2_collective.py), [adaptive tests](../../tests/volume2/test_volume2_adaptive.py) and [observable error tests](../../tests/volume2/test_volume2_goal_residual.py).

~~~sh
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_collective.py'
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_adaptive.py'
python3 -m unittest discover -s tests/volume2 -p 'test_volume2_goal_residual.py'
~~~

The [matched comparison](../../benchmarks/continuations/README.md) records measured costs. An absolute squared tolerance of 1/8 gave cap 29 and achieved bond one. With cap one and relative squared tolerance 1/8, the spiked diagonal succeeded and the flat diagonal stopped at the first cut. Section 8 relates the [residual calculation](../../code/controlled_contraction/controlled_goal_residual.py) to one chosen output.

## Rebuild the paper

From the repository root with Python and TeX Live installed, run

~~~sh
python3 papers/build.py gaussian_tensor_trains
~~~

The checked PDF is written to **build/standalone/gaussian_tensor_trains/main.pdf**.
