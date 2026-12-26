# Reviewing the mixed approximation bound

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Build instructions](README.md) · [Source](main.tex)

## Contribution and attribution

We prove a product lower bound for the distance to a **coherent sum** of arbitrary stabilizers and one physical network across a specified cut. We then construct explicit cubic phase pairs for which every train order or binary tree yields a useful cut. The sign of the same pair's Forrelation is easy to compute given the graph and shift.

- **Lemma 2** applies an established complex projection identity, [Bloch and Karp, Lemma 4.11](https://arxiv.org/pdf/2109.04558v3#page=27), to a separate dictionary budget on every fiber. [Rambhatla, Li and Haupt](https://arxiv.org/pdf/1902.08171) study recovery with a global sparsity budget. We use a uniform distance bound that allows unrestricted cancellation.
- **Proposition 3** evaluates [Forrelation](https://arxiv.org/abs/1411.5729) for the translated pair. [Bravyi et al., Theorem 5](https://arxiv.org/pdf/2102.06963v2#page=6) give randomized estimates for two-local graph factors. Here a direct identity for cubic phases gives the exact sign.
- **Theorems 4 and 1** combine [the all-length CCZ inequality](https://arxiv.org/pdf/2612.22763v1#page=2) with graph-state cut ranks on the same slices. The bound addresses coherent addition. A mixture of projectors would lose the cross terms.

## Proof details

1. **Lemma 2.** Use a row-orthonormal basis of the *actual* cut rank. Cofactor contraction uses ordinary matrix multiplication over complex numbers. Only the squared-modulus sum introduces conjugation. The vectors need no normalization or inverse minors, even for vanishing determinants. Sum the inequalities for all column subsets before comparing to the singular-value tail. The lemma permits different dictionary expansions on each fiber.
2. **Proposition 3.** Check the four contributions for the two switch bits, including the signs of the off-diagonal terms and the final normalization. The first equality holds for any Boolean polynomial in the displayed pair. The graph-specific bias follows by averaging the edge controls. Exact evaluation of the independent-set count is unnecessary for the sign. No claim is made about recognizing the family after an unknown change of coordinates.
3. **Theorem 4.** Choose the majority groups for the given physical cut before slicing. Exactly three bits from each selected group survive. The surviving vertex register is disjoint from the chosen triples. All remaining bits are fixed and the state is flat, giving a uniform mean of rescaled squared errors. Projection of one stabilizer onto computational coordinates yields a scaled stabilizer or zero. The edge controls are independent under this mean. The induced matching is in the crossing graph, so internal edges contribute only row or column signs.
4. **Theorem 1.** Count vertex leaves when selecting the balanced edge. Network bonds upper-bound flattening rank. A maximal induced matching is large by bounded degree and edge expansion. At fixed error, use a strict exponent smaller than both thresholds in Section 6. The statement applies to the constructed infinite sequence of dimensions.
5. **Outside the claim.** An unrestricted Clifford applied to a network, multiple trains with no shared low-rank cut, and direct scalar algorithms fall outside this argument.

## External inputs

| Source | Role in the proof |
| --- | --- |
| [Labib and Russo, v1](https://arxiv.org/abs/2612.22763v1) | The second part of Theorem 1 supplies exponent 0.013612 per CCZ triple at every length. The fixed-error asymptotic part alone cannot justify the finite estimate. |
| [Arithmetic tensor geometry, December 11 edition](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) | The planar approximation result enters through Labib and Russo. The geometric theorem and its reduction have not been independently reproduced here. |
| [Hein, Eisert and Briegel](https://arxiv.org/abs/quant-ph/0307130), [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) | Distinguish graph cut rank and optimized tree width from an additive stabilizer correction. |
| [Masot-Llima and Garcia-Saez](https://arxiv.org/abs/2403.08724), [Shao et al.](https://arxiv.org/abs/2612.05603) | Compare a network in a stabilizer basis with a physical network plus an independent stabilizer sum. [Shao et al., Sec. IV and Appendices G–H](https://arxiv.org/html/2612.05603v1) derive a bound for the trace of the seventh power using Pauli moments and derivative ranks. Their Clifford optimization and convex hull use different admissible approximants from the coherent sum here. |
| [Lee](https://homes.cs.washington.edu/~jrl/papers/pdf/margulis.pdf) | The explicit expanding family in Section 6 can be replaced by any bounded-degree family with uniform positive edge expansion. |

## Reproducible checks

The [local check](check_complex.py) covers 352 numerical frame and dictionary cases, 240 with a positive lower bound, and tests the graph bias over all 75 labelled simple graphs of orders 1–4. It uses a coordinate dictionary and checks the graph and triple factors separately. It does not optimize over arbitrary stabilizer sums or certify the external CCZ bound.
