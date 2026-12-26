# Quadratic constraints and exact sampling from quantum circuit path sums

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

**Theorem 5.4 gives the search algorithm.** We take an arbitrary binary alternating matrix space, find a largest subspace of upper rank two and return a certificate in the input coordinates. The classification into common factors and three-dimensional supports is classical. We use a dimension argument and one row-plane extension to make the search exponential only in the codimension, with the same exponent as expansion.

## Central exact theorem chain

The input is a rationally normalized quadratic phase subject to quadratic zero tests. In the open case, some variables are left free and the identity must hold at each boundary value.

1. **Complete capped core discovery (Theorem 5.4).** For a test-polarization span S and cap c, decide whether S contains a whole-span rank-at-most-two subspace of codimension at most c in `2**(c+O(1))*poly(N)`. The proof explicitly covers large common-factor cores and the cases with three-dimensional support, including dimensions zero, one and two. Positive certificates are polynomially verifiable. Establishing maximality also requires the failures at smaller caps.
2. **Reusable representation (Theorem 6.4 and Corollary 6.6).** A verified core gives at most `4*2**c` signed Gaussian terms. A supplied rank-h initial slice gives `4*2**(h+c)`. Affine kernel tests and constant terms are retained. The character factor and internal Gauss multiplicity appear in each exact coefficient.
3. **Full quadratic-fiber laws (Theorem 7.2).** A cubic phase quadratic in hidden fibers has masses `2**(d-r(z)-b)` on the vanishing-radical locus. Constant-polarization pencil slicing and core construction produce exact reusable affine queries. Positivity follows from the squared-fiber identity. Unit total mass is checked.
4. **Sampling (Theorems 7.5 and 7.6).** Sampling by a uniform random integer gives bounded-work sampling and expected-work conditioning without inverse-event-probability dependence. The smallest positive point probability proves the exact optimal worst-case fair-bit budget `B*=b-d+r_*` for the original output distribution.

A terminal law preserves diagonal statistics and allows adaptive classical queries about the same endpoint. An open Gaussian conversion preserves the pointwise boundary function. The [parity experiment](../../examples/coarse_computer.py) in §9 illustrates why a coarse outcome needs a separate update rule when later gates can interfere. The prefix algorithm uses exact masses, but the denominator lower bound applies to every exact fair-bit sampler irrespective of how it generates its outputs.

## Setup versus queries

The direct mixed algorithm remains a baseline and fallback. Direct Fourier expansion needs `2**rho` terms. The core method can reduce this to `4*2**c`, but finding the core costs `2**(c+O(1))`. The full-law theorem similarly separates pencil/core setup from each later affine query. All slices in $\mathcal J$ pay for failed searches and planned branches. On the normalized example after Theorem 7.2, the slice $w=0$ has defect $t$ and forces contradictory values of $y$. It contributes zero mass after $2^{t+1}$ planned branches. The slice $w=1$ has one term and supports every subsequent query. Only that slice contributes to $r_*$. The fixed query overhead also covers an empty representation when normalization is optional. By default `compile_fiber_law` finds the minimum defect on each slice. Failed attempts count toward the same per-slice work cap. Passing an integer `max_core_defect` instead runs a single feasibility test. A loose cap can allow an unnecessarily large expansion. See the [matched query and feedback experiments](../../benchmarks/continuations/README.md).

## Primary comparisons and attribution

| Primary source | Established ingredient | Attribution and scope |
|---|---|---|
| [Ghorpade, Patil and Pillai, Theorem 6](https://arxiv.org/pdf/0710.5161#page=5) | Classification of spaces of decomposable forms | This gives the common-factor and three-dimensional alternatives at defect zero. Theorem 5.4 searches for such a space inside a supplied span at positive defect. |
| [Byrne, Longobardi and Trombetti](https://arxiv.org/abs/2602.04080v3) | Shortening a restricted rank-metric code to a column support | All forms in a full star have rank at most two, yet their columns together span the full ambient space. Upper rank permits this case. |
| [Cai, Guo and Williams, Theorem 1.1](https://arxiv.org/pdf/1307.7430#page=2) | Search for a holographic transformation of a set of signatures | Here the witness is a basis of a subspace, with codimension measured inside the test-polarization span. |
| [De Colnet et al., Lemma 3(iv)](https://arxiv.org/pdf/2605.29944#page=21) and [Geerts et al., Proposition 7.1](https://arxiv.org/pdf/2610.00547#page=35) | Marginalization of quadratic phases on affine support with free variables retained | Lemma 6.3 specializes this operation to binary signs and keeps the scalar. The term bound in Theorem 6.4 concerns the preceding conversion of quadratic constraints. |
| [Saad et al., Theorem 2.1 and Example 2.2](https://arxiv.org/pdf/2003.03830v2#page=3) | Binary trees for sampling discrete laws | The denominator argument is elementary. We compute and attain the bound from the largest hidden rank among positive-mass slices. |
| [Bravyi, Gosset and Liu, p. 2](https://arxiv.org/pdf/2112.08499#page=2) | Prefix sampling from marginals | Here the query cost depends on the constructed expansion. The minimum worst-case bit count applies to the original output distribution before merging. |
| [Gold](https://doi.org/10.1109/TIT.1968.1054106) | Classical binary-field cube map | Appendix B studies the mixed exponent for one presentation and gives a separately supplied nonlinear certificate. |
| [Dehaene and De Moor](https://doi.org/10.1103/PhysRevA.68.042318) | Stabilizer/quadratic phase arithmetic | The boundary function must keep its original coordinates and exact scalar through the conversion. |
| [Montanaro](https://arxiv.org/abs/1607.08473) | Low-degree circuit phase sums | Theorem 7.2 constructs the full law when the phase on each hidden fiber is quadratic. |
| [Viola, Theorem 2](https://www.khoury.northeastern.edu/home/viola/papers/d.pdf#page=3) | Fixed-degree polynomial-bias PRG | Appendix A gives the small-bias strings, the $8h$-bit seed enumeration (more than $s^8(16/\eta)^{64}$ seeds for $s\ge1$) and the normalization coefficient of the quartic quotient. The implementation stops after the symbolic quotient. |

A fair cost comparison fixes the input representation, output task and number of queries. Compare setup plus all queries against direct Fourier expansion and suitable bounded-width algorithms. A smaller expansion may still cost more for a single query.

## Proof details that determine the cost

- Every qualifying core meets any fixed $(c+1)$-dimensional subspace in a nonzero form. Its row plane exposes all three possible nonzero common factors. If the target dimension is three and no factor works, a simultaneous kernel tests whether the plane extends to a full three-dimensional support. This removes the need to enumerate pairs of forms.
- The open calculation carries the affine kernel and all constant parts of the original constraints. Its coefficient is $\kappa 2^{a-\operatorname{rank}(H)-r/2-\rho}$ when $\rho$ independent tests are dualized. Leaving out the last factor would change every output mass.
- The squared-fiber identity ensures nonnegativity. We check total mass separately. Translation orthogonality suffices for normalization and is stronger than that scalar check.
- A highest-rank positive slice contains a feasible endpoint and realizes the smallest nonzero point probability. Merging endpoints can reduce the denominator. The optimum applies before merging.
- The quartic degree estimate applies to a single quotient. The Gold example bounds the exponent for linear slicing and dualization. Its nonlinear certificate shows directly why that bound cannot govern all algorithms.

## Validation evidence and limitations

The current build has no unresolved or multiply defined references and no overfull boxes. Independent exact checks include all 2,825 subspaces of Alt(F₂⁴), 11,300 capped core decisions, 915 pointwise open-boundary comparisons, and all 16 focused output-law test groups. Existing closed preprocessing, finite-field and symbolic quartic-quotient suites also pass. The zero-defect affine cells are checked after affine scrambling. Nonzero defect, high individual rank, nonuniform variable pencils, non-dyadic conditioning, normalization failures and work caps are tested.

Run `python3 literature/check_m4.py --repo` to compare both the standalone decision rule and the implementation, including its coordinates and geometric witnesses. All 27,192 decisions agreed. These include every subspace in four variables, 318 cases in five variables and 324 seeded cases at six larger widths through 24 variables. At those larger widths the oracle exhausts subspaces of the input coefficient space of dimension at most six. The common-factor argument has [partial formal coverage](../../formal/STATEMENTS.md). The row-plane extension and runtime analysis are mathematical proofs in Section 5. The implementation takes the initial slice as input. It does not implement the quartic pseudorandom generator or search for unrestricted nonlinear substitutions.
