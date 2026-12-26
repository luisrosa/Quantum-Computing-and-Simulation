# Exact and additive contraction of weighted quadratic sums

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes · Research draft

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Attribution and proof guide](REVIEW.md)

Two contributions can both be large and nearly cancel. We recognize when they multiply the same remaining sum, even if the signs agree only after we impose the affine constraints. In Figure 1 two transitions save $b+1$ requested bits at dyadic target accuracy. Theorem 6.2 tells us how to account for the cost of finding that cancellation.

## From an explicit sum to an error bound

| Step | What we establish |
|---|---|
| Declare the input | Section 2 fixes a common number field and counts every table entry. Section 5 specializes to rational weights and Boolean quadratic signs. |
| Estimate one residual sum | Sections 3–4 use independent block laws with the affine equations inside the expectation. A large minor certifies cancellation. If no admissible pivot extends the minor, symmetric completion gives exact summation. |
| Merge the prefix rows | Section 5 keeps a syndrome and the character on the remaining kernel. We move the sign on the translated fiber into the coefficient. |
| Set the precision | Proposition 6.1 and Theorem 6.2 use the mass after merging. Only the remaining tables need spread. Every transition and residual call counts. |
| Allow overlapping observations | Sections 7–8 use a separate attenuation hypothesis and can discard some branches while summing others exactly. |
| Interpret the width | Appendix A computes the full unfolding rank and gives a family with constant scalar and hard order selection. |

Appendix C of the [Pauli paper](../pauli_contraction/main.pdf) uses the full-support estimates from Sections 3–4 for its Fourier expansion. Here they set the work at a prescribed cut.

We take the order and cut as inputs. Trying several orders costs the sum of the attempts. The exact tensor rank equality assumes consistent equations, a nonzero scalar and nonzero local entries.

## Reproduce

Run from the repository root with Python 3 and a full TeX Live installation.

```sh
python3 papers/build.py weighted_quadratic
python3 -m unittest discover -s tests/weighted_quadratic -v
python3 code/controlled_contraction/controlled_trellis_checks.py
python3 benchmarks/weighted_quadratic/run_scaling.py
```

## Prescribed cuts

[The combined evaluator](../../code/weighted_quadratic/prefix_suffix.py) uses exact rational coefficients for the prefix, then normalizes each future table and calls the eighth-cyclotomic-field evaluator with the remaining affine equations. The caller supplies a block order and cut. A failed work cap raises `ResourceLimit`.

```python
import sys
from fractions import Fraction as F
sys.path[:0] = ["code/controlled_contraction", "code/weighted_quadratic"]
from controlled_cubic import Affine
from controlled_trellis import WeightedGaussianChart
from prefix_suffix import evaluate_cut

b = 64
fair = (F(1, 2), F(1, 2))
chart = WeightedGaussianChart(
    (1, 1, 1), frozenset({3, 5}), (Affine(6, 1),),
    ((1, 1-F(1, 2**b)), fair, fair), 2**b,
)
for cut in (0, 1, 3):
    result = evaluate_cut(chart, cut, F(1, 1024), regime="full")
    print(cut, result.certificate["suffix_precision"], result.value)
```

The phase is $(-1)^{x(y+z)}$, and the equation is $y+z=1$. At cuts zero and one the sufficient precisions are 75 and 10 bits. The complete trellis uses eight transitions. All three return $1/2$ exactly. The precision reduction alone gives no timing advantage.

The benchmark writes `build/benchmarks/weighted_quadratic/scaling_results.json`. It contains 15 scaling cases and nine runs comparing the three cuts at $b=8,64,256$. The record includes source hashes and machine-dependent timings. Use `--output PATH` to choose another JSON file or `--refresh` to replace the [tracked run](../../benchmarks/weighted_quadratic/scaling_results.json).

For certificate replay, [decode_rational](../../code/weighted_quadratic/certificate_rationals.py) accepts ordinary fraction strings and `qhex1:NUM/DEN`, whose two integers use base 16. The latter format is emitted when either integer exceeds 2048 bits. No interpreter-wide limits are changed.
