# Exact and additive contraction of weighted quadratic sums

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes · Research draft

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Attribution and proof guide](REVIEW.md)

Table 1 compares three ways of evaluating the same sum. At $b=256$ and absolute error $2^{-10}$, two transitions reduce the sufficient precision from 267 bits to 10 because the affine equation makes the two future rows differ by a sign. For the proof, start with the row classification and exact recurrence in Section 5. Proposition 6.1 proves monotonicity after merging and Theorem 6.2 charges the work on both sides of the cut. Sections 3–4 supply the cost of one normalized suffix call.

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

The [201-bit example](../../tests/examples/check_m2a.py) in Section 8.1 shows when this precision saving changes the stopping decision. The original order exceeds the state limits for both direct methods. Two prefix transitions allow a zero estimate with error at most $2^{-10}$. Interleaving the remaining pairs gives an exact answer at width one.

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
from controlled_trellis import WeightedGaussianChart, reorder_blocks
from prefix_suffix import evaluate_cut

b = 256
fair = (F(1, 2), F(1, 2))
chart = WeightedGaussianChart(
    (1, 1, 1), frozenset({3, 5}), (Affine(6, 1),),
    ((1, 1-F(1, 2**b)), fair, fair), 2**b,
)
for order in ((0, 1, 2), (1, 2, 0)):
    ordered = reorder_blocks(chart, order)
    for cut in range(4):
        r = evaluate_cut(ordered, cut, F(1, 1024), regime="full")
        print(order, cut, r.stats["prefix_transitions"],
              max(r.stats["retained_rows"]), r.certificate["mass_bound"],
              r.certificate["suffix_precision"], r.stats["suffix_calls"], r.value)
```

The phase is $(-1)^{x(y+z)}$ and the equation is $y+z=1$. Table 2 compares orders. Starting with $x$ leaves one row after two transitions, with a 10-bit target. Starting with $y$ uses the same two transitions but leaves two rows, each at 267 bits. Both orders finish exactly in eight transitions. Every cut here returns $1/2$ exactly. The change in the sufficient precision budget alone establishes no runtime advantage.

The benchmark writes `build/benchmarks/weighted_quadratic/scaling_results.json`. It contains 15 scaling cases and nine runs comparing the three cuts in Table 1 at $b=8,64,256$. The code above reproduces the additional order comparison. The record includes source hashes and machine-dependent timings. Use `--output PATH` to choose another JSON file or `--refresh` to replace the [tracked run](../../benchmarks/weighted_quadratic/scaling_results.json).

For certificate replay, [decode_rational](../../code/weighted_quadratic/certificate_rationals.py) accepts ordinary fraction strings and `qhex1:NUM/DEN`, whose two integers use base 16. The latter format is emitted when either integer exceeds 2048 bits. No interpreter-wide limits are changed.
