# Which part of the estimate needs a new argument?

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Build and checks](README.md)

The first place I would look is Theorem 6.2. I want the precision for each remaining sum to depend on the cancellations I have already obtained. Proposition 6.1 gives the decreasing absolute bound. Theorem 6.2 shows why the remaining tables still satisfy the required spread condition and counts both the prefixes and the approximation calls.

## What I would claim

The strongest candidate is the combination of a signed row test on an affine fiber, an exact accounting of the mass after merging and a deterministic approximation cost on the residual product tables. The independent-block cancellation and completion estimates in Sections 3–4 merit a separate check. The triangle inequality used to compose the errors is elementary.

| Earlier result | What still needs comparison |
|---|---|
| [Kashyap, Section 2.2 and Theorem 3.2](https://arxiv.org/abs/0705.1384) relates trellis width to matroid pathwidth. | Check the extra character rank on the two kernels. The layout example keeps the scalar fixed. |
| [De Colnet et al., Theorem 3 and Section 3.3](https://arxiv.org/pdf/2605.29944v2) already give linear-layout evaluation and switches to a stabilizer method. [Kuyanov and Kissinger](https://arxiv.org/abs/2603.06764) contract ZX diagrams given a rank decomposition. | Start from the same explicit inputs. Charge any conversion to local factors, order selection, construction work and all failed attempts. A base-two dependence on linear width is known. |
| [Pashayan, Wallman and Bartlett](https://arxiv.org/abs/1503.07525) use quasiprobability mass to control sampling cost. | Distinguish the probability of a sampling failure from a deterministic absolute error. Compare masses after the same exact simplifications. |
| [Trevisan](https://eccc.weizmann.ac.il/report/2002/069/) gives deterministic approximate counting for bounded-width formulas. | Check the change from coordinate clauses to overlapping linear observations with complex weights and a residual quadratic phase. |

## Proof checks

1. Does the maximal search test both orientations and give the claimed symmetric completion? Count the conditioned blocks as well as the final rank.
2. In Section 5, keep the sign on the chosen representative when dropping a character that vanishes on the kernel. Try nonzero affine right-hand sides.
3. In Section 6, leave the equations inside the sum. Replacing the product law with a conditional distribution could invalidate the spread argument.
4. Check that the exact rank statement concerns all continuations of the coefficient tensor. One requested scalar may cost much less.
5. At a common error tolerance, compare summing to the end, estimating from the beginning and stopping at an intermediate cut. The example in Figure 1 proves a precision saving. A speedup needs a comparison of total work.

I found no matching theorem in the sources above. Priority and a uniform improvement over other simulation methods remain unestablished.
