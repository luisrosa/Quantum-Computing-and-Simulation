# Weighted quadratic sums · Attribution and proof guide

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Build and checks](README.md)

We locate the main contribution in **Theorem 6.2**. At a specified cut we use the absolute mass remaining after signed row merging to choose a deterministic precision for each surviving sum. We charge the exact transitions, including those that cancel, and the residual calls. The statement depends on the actual surviving rows and the spread of the suffix alone.

## Attribution by step

| Step | Attribution |
|---|---|
| Sections 3–4, cancellation | [Gowers and Karam, Propositions 1.8 and 4.6](https://arxiv.org/pdf/2209.04932) study restricted multilinear bias. Our quantitative estimate takes independent binary blocks with arbitrary internal dependence, a common atom or parity lower bound and arbitrary phases on the two sides of the cut. |
| Section 4, completion | [Keil, Lemma 4.2](https://arxiv.org/pdf/1308.6680) and [Karam, Proposition 4.1](https://arxiv.org/pdf/2207.08030v3) ([journal version](https://doi.org/10.19086/aic/2026.10)) supply the scalar interpolation. The block extension repairs the alternating defect within untouched blocks to produce a symmetric completion of rank at most $2r$. |
| Section 5 and Appendix A | [Kashyap](https://arxiv.org/abs/0705.1384), [Fattal et al.](https://arxiv.org/abs/quant-ph/0406168) and [de Colnet et al.](https://arxiv.org/pdf/2605.29944v2) supply trellis, stabilizer and Fourier precedents. We specialize these ideas to joint constraint and character coordinates. Full tensor rank measures all continuations. |
| Section 6, mass and cost | [Pashayan et al.](https://arxiv.org/abs/1503.07525) use absolute mass in sampling. [Koukoulekidis et al., Eq. (35)](https://arxiv.org/pdf/2202.12114v2) account for cancellations before sampling. The deterministic suffix guarantee and explicit prefix cost distinguish Theorem 6.2. |
| Section 7 | We extend [Trevisan’s disjoint-clause argument](https://eccc.weizmann.ac.il/report/2002/069/) to direct sums of linear observation spaces with attenuating complex tables and a residual quadratic phase. |

## Three details that control the result

1. **Signs on affine fibers.** If $x_1+x_2=1$, then $(-1)^{x_1}$ and $(-1)^{x_2}$ differ by a minus sign. They induce the same kernel character. Merging without the sign changes the answer.
2. **Independence.** Lemma 3.1 projects successive block images onto quotients to use a parity bound. Conditioning on nonpivot bits works for the stronger full-support hypothesis. We normalize each suffix table separately and keep the syndrome equation inside the sum. Replacing the product law with its conditional distribution would remove the basis for the cancellation estimate.
3. **The two stopping rules.** In Theorem 6.2 a common pivot order gives identical rank tests on every compatible residual row. In Section 7 the restricted observations can differ across branches. The shared-bit example in Section 8 exhibits a mixture of exact and discarded contributions.

Table 1 and Figure 1 illustrate a reduction in the sufficient precision. Table 2 holds the input fixed and varies the order. At equal transition cost, summing $y$ first reveals different syndromes and preserves both contributions. Summing $x$ first reveals a shared row with oppositely signed coefficients. A comparison of runtime also includes the cost of reaching the cut, any attempted orders and the alternative of sampling with the same reduced mass.

The [cut tests](../../tests/weighted_quadratic/test_prefix_suffix.py) compare all cuts of small rational sums with direct enumeration. The [benchmark](../../benchmarks/weighted_quadratic/run_scaling.py) starts from the original sum at each cut and reports both transition counts and work inside each suffix call. In the signed example the elementary constraint substitution gives a direct answer, so the comparison isolates the sufficient error budget.
