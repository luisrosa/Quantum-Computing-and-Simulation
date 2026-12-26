# Reviewing the mixed approximation bound

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Build instructions](README.md) · [Source](main.tex)

## Contribution and attribution

We prove a product lower bound for the distance to a **coherent sum** of arbitrary stabilizers and one physical network across a specified cut. We then construct explicit cubic phase pairs for which every train order or binary tree yields a useful cut. The sign of the same pair's Forrelation is easy to compute given the graph and shift. Theorem 5 also recovers the sign under a promise without either of these inputs.

- **Lemma 2** applies an established complex projection identity, [Bloch and Karp, Lemma 4.11](https://arxiv.org/pdf/2109.04558v3#page=27), to a separate dictionary budget on every fiber. [Rambhatla, Li and Haupt](https://arxiv.org/pdf/1902.08171) study recovery with a global sparsity budget. We use a uniform distance bound that allows unrestricted cancellation.
- **Proposition 3** evaluates [Forrelation](https://arxiv.org/abs/1411.5729) for the translated pair. [Bravyi et al., Theorem 5](https://arxiv.org/pdf/2102.06963v2#page=6) give randomized estimates for two-local graph factors. Here a direct identity for cubic phases gives the exact sign.
- **Theorems 4 and 1** combine [the all-length CCZ inequality](https://arxiv.org/pdf/2612.22763v1#page=2) with graph-state cut ranks on the same slices. The bound addresses coherent addition. A mixture of projectors would lose the cross terms.
- **Theorem 5** gives a [one-sided procedure](readout.tex) under unknown dual changes of coordinates. The [comparison with prior work](../../literature/M6-readout.md) distinguishes this output from finding a tensor decomposition or recognizing a layout. The [centroid calculation in Appendix B](alternatives.tex) can use either the two cubic tensors or the left tensor alone.
- **Corollary 7** uses [Zhu and Hayashi's hypergraph checks](https://doi.org/10.1103/PhysRevApplied.12.054047). We check the generators indexed by the first register, using the paired bit in the second register as a sign correction. The finite cut bound controls every joint string of check results. The resulting local error bound applies to a common substitute prepared before the test, even if it is drawn from a mixture of coherent sums. [Coble et al.](https://doi.org/10.4230/LIPIcs.TQC.2023.14) consider exclusion of stabilizer states at low energy. The present resource bounds cover $J$ stabilizers plus one physical network.

## Proof details

1. **Lemma 2.** Use a row-orthonormal basis of the *actual* cut rank. Cofactor contraction uses ordinary matrix multiplication over complex numbers. Only the squared-modulus sum introduces conjugation. The vectors need no normalization or inverse minors, even for vanishing determinants. Sum the inequalities for all column subsets before comparing to the singular-value tail. The lemma permits different dictionary expansions on each fiber.
2. **Proposition 3.** Check the four contributions for the two control bits, including the signs of the off-diagonal terms and the final normalization. The first equality holds for any Boolean polynomial in the displayed pair. The graph-specific bias follows by averaging the edge controls. Exact evaluation of the independent-set count is unnecessary for the sign. No claim is made about recognizing the family after an unknown change of coordinates.
3. **Theorem 4.** Choose the majority groups for the given physical cut before slicing. Exactly three bits from each selected group survive. The surviving vertex register is disjoint from the chosen triples. All remaining bits are fixed and the state is flat, giving a uniform mean of rescaled squared errors. Projection of one stabilizer onto computational coordinates yields a scaled stabilizer or zero. The edge controls are independent under this mean. The induced matching is in the crossing graph, so internal edges contribute only row or column signs.
4. **Theorem 1.** Count vertex leaves when selecting the balanced edge. Network bonds upper-bound flattening rank. A maximal induced matching is large by bounded degree and edge expansion. At fixed error, use a strict exponent smaller than both thresholds in Section 6. The statement applies to the constructed infinite sequence of dimensions.
5. **Theorem 5.** The rank threshold uses one lost rank in *every* five-bit block. The kernel of the recovered linear functional $h$ is only a first restriction. In the second test the third slot must still range over the entire ambient space. The test identifies the $a$ register. Although the polynomial $P$ ignores unused bits, the quadratic coupling still sees them. Omitting the second radical can change the sign equations. A right-hand constant flip reverses the answer and explains the single bit of right-hand information.
6. **Corollary 7.** Measure $b$ and read the transformed $a$ register to get $Y$. The bits of $S=Y+b$ are the joint check results. For any fixed $s$, condition on $b,h$ and multiply the remaining slice by $Z^{b+s}$. The stabilizer count and cut rank can only decrease. The proof of Theorem 4 applies on $a$ alone. The edge controls are averaged uniformly in the target, even if the substitute has highly nonuniform $b,h$. Sum the slice bounds with their actual masses to bound $\Pr(S=s)$. The largest point mass bounds the Shannon entropy from below. Subadditivity then forces a positive mean fraction of rejections. Each mixture component may have a different order or tree.
7. **Outside the claim.** An unrestricted Clifford applied to a network, multiple trains with no shared low-rank cut, and direct scalar algorithms fall outside this argument.

## External inputs

| Source | Role in the proof |
| --- | --- |
| [Labib and Russo, v1](https://arxiv.org/abs/2612.22763v1) | The second part of Theorem 1 of this public preprint supplies exponent 0.013612 per CCZ triple at every length. The fixed-error asymptotic part alone cannot justify the finite estimate. |
| [Arithmetic tensor geometry, December 11 edition](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) | The planar approximation result enters through Labib and Russo. The geometric theorem and its reduction have not been independently reproduced here. |
| [Hein, Eisert and Briegel](https://arxiv.org/abs/quant-ph/0307130), [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) | Distinguish graph cut rank and optimized tree width from an additive stabilizer correction. |
| [Masot-Llima and Garcia-Saez](https://arxiv.org/abs/2403.08724), [Shao et al.](https://arxiv.org/abs/2612.05603) | Compare a network in a stabilizer basis with a physical network plus an independent stabilizer sum. [Shao et al., Sec. IV and Appendices G–H](https://arxiv.org/html/2612.05603v1) derive a bound for the trace of the seventh power using Pauli moments and derivative ranks. Their Clifford optimization and convex hull use different admissible approximants from the coherent sum here. |
| [Lee](https://homes.cs.washington.edu/~jrl/papers/pdf/margulis.pdf) | The explicit expanding family in Section 6 can be replaced by any bounded-degree family with uniform positive edge expansion. |

## Reproducible checks

The [cofactor check](check_complex.py) covers 352 numerical frame and dictionary cases, 240 with a positive lower bound, and tests the graph bias over all 75 labelled simple graphs of orders 1–4. It uses a coordinate dictionary and checks the graph and triple factors separately. It does not optimize over arbitrary stabilizer sums or certify the external CCZ bound.

The [measurement checks](../../research/cubic_walsh/check_records.py) compare all $2^{20}$ outcomes for each of five settings on a fixed slice of the three-vertex path. Small complex inputs give 1,275 comparisons between local rejection events and joint check marginals. The 64 shift experiments also test equal and orthogonal vectors in an unread register. These calculations check the measurement identities. Corollary 7 relies on the analytic bound and the external CCZ exponent.

The [independent sign checks](../../research/cubic_walsh/check_readout.py) validate both recovered spaces in hidden coordinates, including their dimensions, and compare with the one- and two-sided centroid calculations. The 24 graph cases have widths 37–61. The smaller cases replace the graph by disjoint triples, so complete Walsh sums are feasible at widths 9, 13 and 17. Only the four width-17 variants meet the sufficient global rank condition used by the direct routine.

In [Lean](../../formal/PvBQP/MixedReadout.lean), the graph rank inequalities, the tensor description of the hidden register and the validity of the supplied coordinate change enter as hypotheses. The proofs verify the threshold consequence, test for the $a$ register, second polar, restricted probes, one-sided margin and reindexing. The construction of the spaces from coefficients and the bit bound remain on paper.

## From a sign to an additive estimate

[Corollary 6](estimate.tex) uses the centered restriction to the recovered subspace. Its sign function has autocorrelation with nonnegative Fourier coefficients of total mass one. An average over small-bias directions therefore estimates its squared mean. Every derivative is quadratic and can be summed exactly. The method works for dense graphs. The [Lean proof](../../formal/PvBQP/HiddenEstimate.lean) checks centering, the cutoff error and the weighted inequality conditional on their inputs.

The check at width 37 crosses the cutoff between $1/1000$ and $1/1024$. A separate set of 961 complete Walsh sums tests Appendix B at width nine, including every radical line, all lower nonconstant coefficients on each quotient and the zero case. These are checks on the centroid argument, which has different hypotheses from the graph rank gap.
