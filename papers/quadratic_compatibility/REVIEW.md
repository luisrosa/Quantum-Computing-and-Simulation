# Quadratic compatibility constraints and certified contraction

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

**The best candidate for a distinct result is Theorem 5.4.** Given a basis of a binary alternating matrix space, can we find a subspace of codimension at most `c` in which every form has rank at most two? The structure of such subspaces is classical. The cost of finding one inside a larger space is the issue. Equivalent bounded-codimension searches in exterior algebra deserve further comparison before any claim of priority.

## Central exact theorem chain

The input is a rationally normalized quadratic phase subject to quadratic zero tests. In the open case, some variables are left free and the identity must hold at each boundary value.

1. **Complete capped core discovery (Theorem 5.4).** For a test-polarization span S and cap c, decide whether S contains a whole-span rank-at-most-two subspace of codimension at most c in `2**(2*c+O(1))*poly(N)`. The proof explicitly covers large common-factor cores and the small three-dimensional-support cases, including dimensions zero, one and two. Positive certificates are polynomially verifiable; a polynomial-size negative certificate is not asserted.
2. **Reusable representation (Theorems 6.4 and 6.6).** A verified core gives at most `4*2**c` signed Gaussian terms. A supplied rank-h initial slice gives `4*2**(h+c)`. Affine kernel tests and constant terms are retained. The character factor and internal Gauss multiplicity appear in each exact coefficient.
3. **Full quadratic-fiber laws (Theorem 7.2).** A cubic phase quadratic in hidden fibers has masses `2**(d-r(z)-b)` on the vanishing-radical locus. Constant-polarization pencil slicing and core construction produce exact reusable affine queries. Positivity follows from the squared-fiber identity; unit total mass is checked.
4. **Sampling (Theorems 7.5 and 7.6).** Exact event tickets give bounded-work sampling and expected-work conditioning without inverse-event-probability dependence. The smallest positive point probability proves the exact optimal worst-case fair-bit budget `B*=b-d+r_*` for the raw endpoint law.

A terminal law preserves diagonal output statistics. An open Gaussian conversion preserves the pointwise boundary function. Only the latter supports the continuation operations proved in Section 6.

## Setup versus queries

The direct mixed algorithm remains a baseline and fallback. Direct dualization needs `2**rho` terms. The core method can reduce this to `4*2**c`, but finding the core costs `2**(2*c+O(1))`. The full-law theorem similarly separates pencil/core setup from each later affine query. Failed searches and planned branches are charged. The runtime uses a uniform supplied defect cap. Incremental minimum-defect search is proved separately.

## Primary comparisons and attribution

| Primary source | Established ingredient | Specific interface requiring comparison |
|---|---|---|
| [Ghorpade, Patil and Pillai, Theorem 6](https://arxiv.org/pdf/0710.5161#page=5) | Classification of spaces of decomposable forms | This gives the common-factor and three-dimensional alternatives at defect zero. Theorem 5.4 searches for such a space inside a supplied span at positive defect. |
| [Cai, Guo and Williams, Theorem 1.1](https://arxiv.org/pdf/1307.7430#page=2) | Search for a holographic transformation of a set of signatures | Here the witness is a basis of a subspace, with codimension measured inside the test-polarization span. |
| [De Colnet et al., Lemma 3(iv)](https://arxiv.org/pdf/2605.29944#page=21) and [Geerts et al., Proposition 7.1](https://arxiv.org/pdf/2610.00547#page=35) | Marginalization of quadratic phases on affine support with free variables retained | Lemma 6.3 specializes this operation to binary signs and keeps the scalar. The term bound in Theorem 6.4 concerns the preceding conversion of quadratic constraints. |
| [Bravyi, Gosset and Liu, p. 2](https://arxiv.org/pdf/2112.08499#page=2) | Prefix sampling from marginals | Here the query cost depends on the constructed expansion. The minimum worst-case bit count applies to the raw endpoint law before merging. |
| [Gold](https://doi.org/10.1109/TIT.1968.1054106) | Classical binary-field cube map | Appendix B studies the mixed exponent for one presentation and gives a separately supplied nonlinear certificate. |
| [Dehaene and De Moor](https://doi.org/10.1103/PhysRevA.68.042318) | Stabilizer/quadratic phase arithmetic | The boundary function must keep its original coordinates and exact scalar through the conversion. |
| [Montanaro](https://arxiv.org/abs/1607.08473) | Low-degree circuit phase sums | Theorem 7.2 constructs the full law when the phase on each hidden fiber is quadratic. |
| [Viola](https://eccc.weizmann.ac.il/eccc-reports/2007/TR07-132/index.html) | Fixed-degree polynomial-bias PRG | Appendix A tracks the normalization coefficient of the quartic quotient. The code does not implement the generator. |

A fair cost comparison fixes the chart, output task and number of queries. Compare setup plus all queries against direct Fourier expansion and suitable bounded-width algorithms. A smaller expansion may still cost more for a single query.

## Specific proof-review questions

1. Does the core finder cover every possible qualifying core, including the codimension/dimension threshold and non-common-factor three-dimensional case?
2. Does restriction kill the entire core while retaining the affine kernel and all constant parts of lifted tests?
3. Does the open Gauss proof keep the original boundary and use `κ*2**(a-rank(H)-r/2-rho)` with the correct character denominator?
4. Does the full-law proof distinguish probability positivity, scalar normalization and the stronger balance identities?
5. Does the maximum-rank positive slice realize the smallest positive point probability, and does the fair-bit lower bound apply only before merging outputs?
6. Are setup and failed discovery charged separately from the reusable query bound, with direct dualization retained?
7. Do the appendices keep their one-shot degree and normalization hypotheses and their format-specific scope for the Gold example?

## Validation evidence and limitations

The current build has no unresolved or multiply defined references and no overfull boxes. Independent exact checks include all 2,825 subspaces of Alt(F₂⁴), 11,300 capped core decisions, 915 pointwise open-boundary comparisons, and all 13 focused output-law test groups. Existing closed preprocessing, finite-field and symbolic quartic-quotient suites also pass. The zero-defect affine cells are checked after affine scrambling; nonzero defect, high individual rank, nonuniform variable pencils, non-dyadic conditioning, normalization failures and work caps are tested.

The finite tests check the code on the stated inputs. The quartic PRG, unrestricted nonlinear search, and best general slice optimization remain outside the implemented interface.
