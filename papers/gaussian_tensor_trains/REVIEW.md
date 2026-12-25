# Reviewing the conversion from Gaussian sums to tensor trains

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Build instructions](README.md) · [References](references.tex)

## What part needs a novelty check?

Start with [Shi, Ruth and Townsend, Theorem 3.2](https://arxiv.org/pdf/2111.10448#page=6). Equations (3.1) and (3.2) already assemble neighboring orthonormal bases into tensor-train cores and bound the squared error by the sum of the original unfolding losses. I use the same projection principle. My input gives a list of quadratic signs. A single basis vector can have exponentially many coordinates.

The candidate contribution in Theorem 5.4 is finding and certifying suitable original columns from this list, then computing every core using overlaps in the original field. Check the cost of each step against the length of the list, the numerical ranks and the number of bits in the tolerances. A low-rank existence theorem alone does not settle this question.

| Comparison | What to check |
|---|---|
| [Oseledets and Tyrtyshnikov](https://doi.org/10.1016/j.laa.2009.07.024), [Savostyanov](https://arxiv.org/abs/1305.1818) | TT-cross interpolation already exploits suitable submatrices. In Section 4, check the cost of finding a pivot in the residual and the scope of the rejection minor for a fixed order. |
| [Chen et al., Eq. (5.3)](https://arxiv.org/pdf/2207.06503#page=20) | Randomly pivoted Cholesky gives the same expected trace decrease on the column Gram matrix. Lemma 5.1 finds a column attaining at least that mean by comparing prefix totals. The cost of computing those totals on an implicit matrix is the relevant distinction. |
| [Gao](https://arxiv.org/abs/1410.5688) and [O’Donnell and Venkateswaran](https://arxiv.org/abs/2103.07827) | The projection argument follows the sequential measurement literature. Track which vector is used to compute each loss. Figure 1 shows why the distinction matters. |
| [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) | Constructing a tree description of a graph state at low Schmidt-rank width is established. Here a fixed order and cancellations in a sum determine the relevant ranks. |
| [Lami and Collura](https://doi.org/10.1103/PhysRevLett.133.010602) | Learning the stabilizer group of a matrix product state is a broader task. The moment test of [Haug and Piroli](https://arxiv.org/abs/2207.13076) already suffices for a decision. Check the exact witness and query requirements here. |

For an independent comparison I would look first for an implicit-input version of parallel tensor-train approximation with deterministic column selection and a checkable residual. A priority claim would need to address that case.

## Proof checks

| Issue checked | Resolution in the manuscript |
| --- | --- |
| Interference in a Gaussian sum | Affine masses and equality expand every pair of atoms. A sum of individual atom masses is never substituted for the physical mass. |
| Closed/open Gaussian elimination | The local proof parametrizes the affine fiber, reduces the internal quadratic polarization, evaluates each symplectic pair, and retains radical affine constraints on the output. |
| Complete Gaussian recognition | Support-hull discovery uses exact outside mass, phase samples specify the unique candidate, and a full residual norm verifies it. Train recognition uses only prefixes and one parity at a time, followed by independent stabilizer conditions. |
| Rank discovery without a dense tensor | Every pivot is an original amplitude entry. A nonzero Schur residual supplies a new row/column and a larger nonsingular original minor. The fixed cut/order is part of a rejection certificate. |
| Exact field inverses and coefficient size | Fixed-degree exact field arithmetic and original minor bounds control bit lengths. No numerical-conditioning hypothesis is silently substituted for exact algebra. Incoming train gauges are charged before original-amplitude recanonicalization. |
| Recursive symbolic growth | Exact residuals have at most `J + s^2 J^2` atoms, and orthogonal residuals at most `J + s^2 J^3`, because each is rebuilt from original columns and original Grams. A projected state is not repeatedly expanded as a new Gaussian list. |
| Approximate extraction guarantee | Purity-controlled column discovery captures at least `1/(4r)` of the current residual mass while that mass exceeds `e` and the original rank-`r` tail is at most `e/2`. The attained residual is exactly checked. Search-cap failure has no best-rank lower-bound interpretation. |
| Projection-chain error | The proof bounds the final squared error by the sum of residuals of the original vector under each projector. It also derives `eta <= 4S`. These data are distinguished from observed norm loss along an iterative computation. The relation to the quantum union-bound literature is cited. |
| Train rank and explicit cores | Descending prefix projections preserve ranks already imposed at larger cuts. Adjacent original-column Gram overlaps give the explicit core formula, including the two-site case. |
| Normalization and output law | Selected-observable error uses the original norm denominator. The separate normalized-law lemma derives the sharper `TV <= sqrt(epsilon/T)` bound by distance to the span of the approximate vector. |
| Randomness contract | General exact sampling has expected polynomial work and potentially unbounded bits. A separate verified dyadic-denominator contract gives a bounded ticket sampler; literal circuits satisfy it. |
| Complete exact hybrid | Gaussian recognition precedes format loss, so return counters refer to the actual states. A failure includes the first violating prefix, a rank minor, and replay provenance. Every failed cap stage is included in the adaptive bound. |
| Independent factors and pruning | Components are constructed from the literal gate-support graph. The selected-observable support cone is a conservative causal support calculation. Full-law sampling retains every component. |
| Static versus hereditary approximation | The static theorem is never used as a gate-closure theorem. The rotating-line example explains why small observed norm loss alone cannot control a long computation independently of its length. |

## Two examples to check by hand

In Example 5.6, take m = 8 and squared tolerance 1/8. The middle matrix has rank 256. Keeping its first diagonal entry bounds the squared residual at every cut by 1/256. Summing over the fifteen cuts gives at most 15/256, less than half the requested tolerance. This checks the rank-one premise, without requiring the algorithm to return a rank-one train.

In Figure 1, compare the last projection of the *original* vector with the last projection of the *current* vector. Only the latter loses little norm when the number of steps is large. This is why the adaptive circuit application uses exact changes of representation.
