# Exact and additive contraction of weighted quadratic sums

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes · Research draft

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Attribution and proof guide](REVIEW.md)

Two contributions can both be large and nearly cancel. We recognize when they multiply the same remaining sum, even if the signs agree only after we impose the affine constraints. In Figure 1 two transitions save $b$ bits of precision. Theorem 6.2 tells us how to account for the cost of finding that cancellation.

## From an explicit sum to an error bound

| Step | What we establish |
|---|---|
| Declare the input | Section 2 fixes a common number field and counts every table entry. Section 5 specializes to rational weights and Boolean quadratic signs. |
| Estimate one residual sum | Sections 3–4 use independent block laws with the affine equations inside the expectation. A large minor certifies cancellation. A small terminal minor leads to exact summation. |
| Merge the prefix rows | Section 5 keeps a syndrome and the character on the remaining kernel. We move the sign on the translated fiber into the coefficient. |
| Set the precision | Proposition 6.1 and Theorem 6.2 use the mass after merging. Only the remaining tables need spread. Every transition and residual call counts. |
| Allow overlapping observations | Sections 7–8 use a separate attenuation hypothesis and can discard some branches while summing others exactly. |
| Interpret the width | Appendix A computes the full unfolding rank and gives a family with constant scalar and hard order selection. |

We take the order and cut as inputs. Trying several orders costs the sum of the attempts. The exact tensor rank equality assumes consistent equations, a nonzero scalar and nonzero local entries.

## Reproduce

Run from the repository root with Python 3 and a full TeX Live installation.

```sh
python3 papers/build.py weighted_quadratic
python3 -m unittest discover -s tests/weighted_quadratic -v
python3 code/controlled_contraction/controlled_trellis_checks.py
python3 benchmarks/weighted_quadratic/run_scaling.py
```

The exact trellis uses rational coefficients. The separate weighted-sum implementation works over the eighth cyclotomic field. Theorem 6.2 proves a bound for composing the calls. The implementation provides the evaluators separately. It leaves the cut to the caller.
