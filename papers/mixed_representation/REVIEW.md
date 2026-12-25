# Reviewing the mixed approximation bound

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

**Status on 25 December 2026** — Research draft. The proof has not received independent peer review. The main theorem depends quantitatively on a recent preprint. This manuscript makes no claim of priority.

## Claim to check

For a fixed graph and shift, either input state is expensive to approximate as the sum of a stabilizer combination and one physical low-bond tree network. The tree may be chosen after seeing the state. For bounded-degree edge expanders the larger of the two budgets grows exponentially at every fixed Euclidean error below one. The signed observable nevertheless has a linear-time sign from the construction.

## Proof dependencies and possible failure points

1. **Lemma 2.** Use a row-orthonormal basis of the *actual* cut rank. Cofactor contraction uses ordinary matrix multiplication over complex numbers. Only the squared-modulus sum introduces conjugation. The vectors need no normalization or inverse minors, even for vanishing determinants. Sum the inequalities for all column subsets before comparing to the singular-value tail. The lemma permits different dictionary expansions on each fiber.
2. **Proposition 3.** Check the four contributions for the two switch bits, including the signs of the off-diagonal terms and the final normalization. The first equality holds for any Boolean polynomial in the displayed pair. The graph-specific bias follows by averaging the edge controls. Exact evaluation of the independent-set count is unnecessary for the sign. No claim is made about recognizing the family after an unknown change of coordinates.
3. **Theorem 4.** Choose the majority groups for the given physical cut before slicing. Exactly three bits from each selected group survive. The surviving vertex register is disjoint from the chosen triples. All remaining bits are fixed and the state is flat, giving a uniform mean of rescaled squared errors. Projection of one stabilizer onto computational coordinates yields a scaled stabilizer or zero. The edge controls are independent under this mean. The induced matching is in the crossing graph, so internal edges contribute only row or column signs.
4. **Theorem 1.** Count vertex leaves when selecting the balanced edge. Network bonds upper-bound flattening rank. A maximal induced matching is large by bounded degree and edge expansion. At fixed error, use a strict exponent smaller than both thresholds in Section 6. The statement applies to the constructed infinite sequence of dimensions.
5. **Outside the claim.** An unrestricted Clifford applied to a network, multiple trains with no shared low-rank cut, and direct scalar algorithms fall outside this argument.

## Which part appears distinctive?

The candidate contribution is the product bound for a *coherent addition* on the same restricted slices. Allowing one physical tree plus an independent stabilizer sum changes what must be ruled out. There is no bound on the separate norms of the summands.

The cofactor identity itself follows from Cauchy–Binet. [Deshpande and Rademacher](https://arxiv.org/abs/1004.4057) use squared minors in volume sampling. [Rambhatla, Li and Haupt](https://arxiv.org/pdf/1902.08171) consider recovery from a low-rank term plus a component sparse in a known dictionary. The latter is a closer comparison than entrywise sparsity. The question for Lemma 2 is whether a prior distance bound already allows a separate dictionary budget on every fiber, with arbitrary complex cancellation.

| Source | What to verify |
| --- | --- |
| [Labib and Russo, v1](https://arxiv.org/abs/2612.22763v1) | The second part of Theorem 1 supplies exponent 0.013612 per CCZ triple at every length. The fixed-error asymptotic part alone cannot justify the finite estimate. |
| [Arithmetic tensor geometry, December 11 edition](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) | The planar approximation result enters through Labib and Russo. The geometric theorem and its reduction have not been independently reproduced here. |
| [Hein, Eisert and Briegel](https://arxiv.org/abs/quant-ph/0307130), [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) | Distinguish graph cut rank and optimized tree width from an additive stabilizer correction. |
| [Masot-Llima and Garcia-Saez](https://arxiv.org/abs/2403.08724), [Shao et al.](https://arxiv.org/abs/2612.05603) | Compare a network in a stabilizer basis with a physical network plus an independent stabilizer sum. [Shao et al., Sec. IV and Appendices G–H](https://arxiv.org/html/2612.05603v1) derive a bound for the trace of the seventh power using Pauli moments and derivative ranks. Their Clifford optimization and convex hull use different admissible approximants from the coherent sum here. |
| [Lee](https://homes.cs.washington.edu/~jrl/papers/pdf/margulis.pdf) | The explicit expanding family in Section 6 can be replaced by any bounded-degree family with uniform positive edge expansion. |

## Reproducible checks

The [local check](check_complex.py) covers 352 numerical frame and dictionary cases, 240 with a positive lower bound, and tests the graph bias over all 75 labelled simple graphs of orders 1–4. It uses a coordinate dictionary and checks the graph and triple factors separately. It does not optimize over arbitrary stabilizer sums or certify the external CCZ bound.

## Review priorities

Check the projected-residual inequality in Lemma 2 independently of the quantum application. Then compare Theorem 4 with the precise class of approximants in the cited network results. The all-length CCZ inequality is an external input to Theorems 4 and 1. The scalar identity in Proposition 3 is proved here without it.
