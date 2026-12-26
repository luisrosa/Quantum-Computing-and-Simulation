# Reviewing the conversion from Gaussian sums to tensor trains

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Build instructions](README.md) · [References](references.tex)

## Contribution and attribution

We give deterministic algorithms that start with a signed list of binary quadratic phases and finish with a train and a checkable bound. The cost includes finding the rows and columns, evaluating their overlaps and controlling the length of every intermediate coefficient. The [literature comparison](../../literature/M5-M6.md) traces each operation to its closest precedent.

| Result | Established ingredient | What we establish for this input |
|---|---|---|
| Theorems 4.1–4.2 | [TT-cross](https://doi.org/10.1016/j.laa.2009.07.024) reconstructs a train from suitable submatrices. | We find the pivots after interference by searching for positive mass in the Schur complement. A failed cap yields an original-entry minor. |
| Theorem 4.4 and Corollary 4.5 | [Pauli-basis trains](https://arxiv.org/abs/2401.16498) imply reconstruction given the cores. [Kalev et al., Proposition 1](https://arxiv.org/pdf/1808.10786v2#page=2) give the generator fidelity bound. | We recover the support equations, scale and phase using point values, prefix masses with at most one parity condition and individual Pauli expectations. |
| Lemma 5.1 and Theorem 5.2 | [Farahat et al., Eq. (17)](https://proceedings.mlr.press/v15/farahat11a/farahat11a.pdf#page=4) give the greedy score. [Chen et al., Eq. (5.3)](https://arxiv.org/pdf/2207.06503v6#page=20) imply the mean decrease. | We evaluate the numerator and denominator summed over a prefix and choose a column attaining at least the mean. |
| Lemma 5.3 and Theorem 5.4 | [Shi, Ruth and Townsend, Theorem 3.2](https://arxiv.org/pdf/2111.10448#page=6) give the adjacent basis construction and sum of losses. | We construct and certify the train using the addresses of the selected columns and their overlaps in the original field. |
| Section 6 | The effect bound is the pure-state trace distance estimate. | The same certificate controls the full record of a finite adaptive experiment. Conditioning on a true event of mass $p>\delta^2$ gives the bound $\delta/\sqrt p$ for vector error $\delta$. |
| Section 7 | [Masot-Llima and Garcia-Saez](https://doi.org/10.1103/PhysRevLett.133.230601) represent coefficients in an evolving stabilizer basis. [Mello, Santini and Collura](https://doi.org/10.1103/PhysRevLett.133.150604) use conjugated rotations in a matrix product operator. | We test the physical state in a fixed order at each prefix and reset the CCZ count at every return to one Gaussian. A failed prefix has a replayable certificate. |

## Proof checks

| Issue checked | Resolution in the manuscript |
| --- | --- |
| Interference in a Gaussian sum | Affine masses and equality expand every pair of atoms. A sum of individual atom masses is never substituted for the physical mass. |
| Marginalization of quadratic phases | The local proof parametrizes the affine fiber, reduces the internal quadratic polarization, evaluates each symplectic pair, and retains radical affine constraints on the output. |
| Complete Gaussian recognition | Support-hull discovery uses exact outside mass, phase samples specify the unique candidate, and a full residual norm verifies it. Train recognition uses only prefixes and one parity at a time, followed by independent stabilizer conditions. |
| Rank discovery without a dense tensor | Every new pivot selects a row and column of the original unfolding. A nonzero Schur complement supplies a new row/column and a larger nonsingular original minor. The fixed cut/order is part of a rejection certificate. |
| Exact field inverses and coefficient size | Fixed-degree exact field arithmetic and original minor bounds control bit lengths. No numerical-conditioning hypothesis is silently substituted for exact algebra. Incoming train gauges are charged before original-amplitude recanonicalization. |
| Recursive symbolic growth | Exact residuals have at most `J + s^2 J^2` atoms, and orthogonal residuals at most `J + s^2 J^3`, because each is rebuilt from original columns and original Grams. A projected state is not repeatedly expanded as a new Gaussian list. |
| Scoring after projection | The trace identity after Theorem 5.2 uses $O(J^4+s^2J^6)$ Gauss calls per prefix for $s$ selected columns. The [tests](../../tests/volume2/test_volume2_collective.py) compare both statistics to dense calculations on every prefix for nonorthogonal selected columns and compare both construction methods on a Walsh input. |
| Approximate extraction | Column selection by conditional expectations captures at least `1/(4r)` of the current residual mass while that mass exceeds `e` and the original rank-`r` tail is at most `e/2`. The attained residual is exactly checked. Search-cap failure has no best-rank lower-bound interpretation. |
| Projection-chain error | The proof bounds the final squared error by the sum of residuals of the original vector under each projector. It also derives `eta <= 4S`. These data are distinguished from observed norm loss along an iterative computation. The relation to the quantum union-bound literature is cited. |
| Train rank and explicit cores | Descending prefix projections preserve ranks already imposed at larger cuts. Adjacent original-column Gram overlaps give the explicit core formula, including the two-site case. |
| Checking the supplied train | `verify_train` rebuilds the selected spaces from addresses, tests the core equations and returns the sum of the original projection losses. It checks a specific choice of basis. A change of basis can break this certificate while preserving all tensor entries. |
| Normalization and output law | Selected-observable error uses the original norm denominator. The separate normalized-law lemma derives the sharper `TV <= sqrt(epsilon/T)` bound by distance to the span of the approximate vector. |
| Random bits | General exact sampling has expected polynomial work and potentially unbounded bits. A verified dyadic denominator gives bounded sampling by a single random integer. The specified circuits satisfy this condition. |
| Switching between exact representations | Gaussian recognition precedes format loss, so return counters refer to the actual states. A failure includes the first violating prefix, a rank minor, and replay provenance. Every failed cap stage is included in the adaptive bound. |
| Independent factors and pruning | Components are constructed from the literal gate-support graph. The backward light cone is a conservative causal support calculation. Full-law sampling retains every component. |
| Repeated approximation | The approximation theorem applies to one input state. The rotating-line example explains why small observed norm loss alone cannot control a long computation independently of its length. |

The [reproduction guide](README.md) distinguishes the rational implementation with uniform tolerances and explicit resource caps from the more general theorem.

## Three examples to check by hand

In Example 5.6, take $m=8$ and squared tolerance 1/8. The middle matrix has rank 256. Keeping its first diagonal entry bounds the squared residual at every cut by 1/256. Summing over the fifteen cuts gives at most 15/256, less than half the requested tolerance. This checks the rank-one premise, without requiring the algorithm to return a rank-one train.

For the two-bit matrix in §8.2, project $(1,0)$ onto the span of $(1,1)$. The residual $(1/2,-1/2)$ has squared norm $1/2$. The [alternative train](../../tests/examples/check_m5.py) attains $13/34$, so a stopped search can miss a feasible bond-one solution.

In Figure 1, compare the last projection of the *original* vector with the last projection of the *current* vector. Only the latter loses little norm when the number of steps is large. This is why Section 7 switches representations exactly.
