# Questions for reviewers

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Structured contraction of Clifford+T circuit expectations](main.pdf) · [Source](main.tex)

The comparison I most want checked is the one in Section 3. If two events constrain the same pair of linear observations, what is lost by replacing each allowed set with its affine hull before intersecting them? Figure 1 is the smallest example. Theorem 3.2 compares the group update with the single-event update in Proposition D.8.

## Suggested checks

1. **Signs in the expansion.** Compare Theorem 2.1 with the ordered product in Appendix D. In particular, follow one signed axis and a nonzero basis address through the endpoint equation and phase.
2. **Exact and additive costs.** Check that the conditioning space in Theorem 3.5 fixes the normalization and leaves affine restrictions. For Theorem 3.8, check the two stopping cases and where the common attenuation enters the absolute bound.
3. **Fourier normalization.** Follow both the Gauss multiplier and the local table masses in Corollary 4.1 and Theorem 4.3. Appendix C gives the independent-block estimate. Appendices A and B account for partial changes of coordinates. A polynomial bound on the transformed description leaves the final summation cost open.
4. **Examples and scope.** Corollary 5.2 concerns every affine basis of a fixed fiber. Proposition 5.4 fixes the magnitudes, scalar and summation space. Canceling adjacent inverse gates is allowed in an unrestricted simulator. The exact interpolation in Corollary 5.3 uses more information than a constant-error estimate.

## Novelty judgment

The strongest candidate is the combination of intersecting path constraints on a shared row space before affine relaxation, extracting the common attenuation, and pricing the exact and additive routes on the resulting representation. None of the comparisons below establishes priority. I would present the regrouping proof and its cost bound together. Intersecting finite sets by itself is elementary.

[Mei, Bonsangue and Laarman](https://arxiv.org/abs/2403.07197) already give a weighted Boolean encoding of Clifford+T simulation. [Forney and Vontobel](https://arxiv.org/abs/1102.0316) already give factor-graph duality. Check the same observable, signs and cost of constructing the tables before inferring an advantage from either representation. Section 5 gives examples for these particular bounds.

## Comparisons

- [Rall et al.](https://doi.org/10.1103/PhysRevA.99.062337) and [Rudolph et al., Figure 5, pp. 12–13](https://arxiv.org/abs/2505.21606) give Pauli propagation baselines. Merging identical current Pauli strings adds coefficients. The operation in Theorem 3.2 intersects constraints on a common row space. Compare the two on the same signed input, observable, simplifications and accuracy, including the cost of building each representation.
- [Pashayan, Wallman and Bartlett](https://doi.org/10.1103/PhysRevLett.115.070501) give a sampling comparison for the role of absolute coefficient mass. Distinguish sampling confidence from a deterministic error bound.
- [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9909094), [Forney](https://doi.org/10.1109/TIT.2011.2104994) and [Vyalyi](https://arxiv.org/abs/cs/0304044) provide the background for Section 5. Separate the particular circuit realization from the code identities and counting theorem it uses.

I would especially appreciate a pointer to an earlier result that gives the same grouped constraint update and cost bound under these input conventions. Those comparisons remain open to independent review.
