# Exact and additive contraction of weighted quadratic sums

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes · Research draft

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Questions for reviewers](REVIEW.md)

Suppose the first bit leaves me with two copies of the same sum. If their coefficients nearly cancel, how many bits of precision could I save by adding the coefficients first? The opening example gives a case where I can save as many as I want. The cost of recognizing and combining the copies is the issue.

## Reading the paper

| Question | Where to look |
|---|---|
| What is given? | Section 2 fixes the arithmetic and the explicit tables. Section 5 specializes to rational weights and Boolean quadratic signs. |
| How can I bound a sum without conditioning away independence? | Sections 3 and 4 keep the affine equations as an indicator under the product law. |
| Which prefix rows can I add? | Section 5 keeps a compatible syndrome and a character on the remaining kernel. The discarded part contributes a sign. |
| At what precision should I evaluate each remaining row? | Proposition 6.1 and Theorem 6.2 charge the work already done, the number of rows and the mass after merging. Only the remaining tables need a spread bound. |
| What if two tables depend on the same bit? | Sections 7 and 8 treat overlapping linear observations with a common attenuation gap. |
| Does a large width make a scalar hard to evaluate? | Appendix A gives the complete coefficient rank and a family where the scalar is always one. |

The order and cut are inputs. If I try several orders, I have to pay for all the attempts. The exact rank equality assumes consistent support, a nonzero scalar and nonzero local entries.

## Reproduce

With Python 3 and a full TeX Live installation, run the first command from the directory containing the papers folder. The remaining commands use a checkout of this repository.

```sh
python3 papers/build.py weighted_quadratic
python3 -m unittest discover -s tests/weighted_quadratic -v
python3 code/controlled_contraction/controlled_trellis_checks.py
python3 benchmarks/weighted_quadratic/run_scaling.py
```

The exact trellis uses rational coefficients. The separate weighted-sum implementation works over the eighth cyclotomic field. Theorem 6.2 proves a bound for composing the calls. Choosing a cut automatically remains outside the implementation.
