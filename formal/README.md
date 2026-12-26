# Lean proofs for the eight manuscripts

The [statement index](STATEMENTS.md) pairs each manuscript claim with the Lean declarations that bear on it. Start with the hypotheses. Having a basis, a rank witness or a list of Clifford terms can change the computational problem substantially.

Take the scalar identity in M6. In [Scalar](PvBQP/Scalar.lean) we start from two Walsh identities. In [MixedExtraWalsh](PvBQP/MixedExtraWalsh.lean) we start from the six-register overlap, evaluate those transforms and sum the four control cases. Both proofs give the same margin. Only the second checks the transforms for these registers. Neither constructs the expander used elsewhere in the paper.

The index counts a statement once, even if several modules contribute to it. A link can cover a lemma inside a longer proof. In particular, a bound on arithmetic operations leaves open the cost of representing the numbers. The formalization covers selected steps in all eight papers. In particular, the linear record results in M1 Appendix F and M4 Appendix C have paper proofs only. M6 Corollary 7 on local measurements and the adaptive continuation argument following M5 Corollary 6.3 currently have paper proofs only.

The [gate witnesses](PvBQP/AffWitness.lean), [factor step](PvBQP/AffFactor.lean) and [local commutation](PvBQP/AffDiamond.lean) support M1's chronology theorem. The [readout proof](PvBQP/MixedReadout.lean) supports M6's hidden-coordinate sign theorem. Read the hypotheses alongside the [coverage notes](STATEMENTS.md). A successful build leaves the coordinate constructions and complexity analysis to the papers.

Two further arguments concern one-sided inputs. [HiddenEstimate](PvBQP/HiddenEstimate.lean) checks centering, the discarded term and an error bound given the Fourier weights in M6. [PathReadout](PvBQP/PathReadout.lean) checks the local counts and parts of sign recovery and magnitude evaluation in M7. The manuscript proofs construct the coordinates and prove the algorithms run in polynomial time under their respective promises.

## Where to start

| Paper | Example of a checked argument | What the argument still needs from the paper |
|---|---|---|
| [M1. Affine cancellation](../papers/affine_cancellation/main.pdf) | [Cancellation](PvBQP/AffSupport.lean), [the strict dimension bound](PvBQP/ZeroSpace.lean), [the permutation obstruction](PvBQP/AffPermutation.lean) and [terminal readout](PvBQP/Sequence.lean). | The general coordinate algorithm, its bit costs and the connection from field components to the full family, including dimension five. |
| [M2A. Weighted quadratic sums](../papers/weighted_quadratic/main.pdf) | [Symmetric completion](PvBQP/Completion.lean), [cut rank and minimality](PvBQP/CutRank.lean), [syndrome convolution](PvBQP/Syndrome.lean) and [prefix error](PvBQP/M2.lean). | The pivot search, construction of the input coordinates, rational bit costs and external layout reduction. |
| [M2B. Clifford+T expectations](../papers/pauli_contraction/main.pdf) | [Pauli paths](PvBQP/Pauli.lean), [grouped refinement](PvBQP/Refine.lean), [Fourier elimination](PvBQP/WQPartial.lean) and [interpolation](PvBQP/Enumerator.lean). | The full circuit compiler, construction of the recursion plan, precision analysis and external counting result. |
| [M3. Clifford reconstruction](../papers/clifford_reconstruction/main.pdf) | [Jet traversal](PvBQP/JetTraversal.lean), [bandwidth](PvBQP/JetBand.lean), [erasure estimates](PvBQP/JetErasures.lean) and [interval bounds](PvBQP/JetInterval.lean). | Building the local expansions and the Hermite grid from the circuit, including precision, rounding and certification of the arithmetic. |
| [M4. Quadratic compatibility](../papers/quadratic_compatibility/main.pdf) | [Rank-two slicing](PvBQP/QuadSlice.lean), [the pair test](PvBQP/QuadSpan.lean), [fiber counts](PvBQP/QuadLaw.lean) and [the optimal fair-bit budget](PvBQP/QuadFair.lean). | Constructing the affine and radical coordinates, the simultaneous extension test for a three-dimensional core, probability queries and input polynomial identities. |
| [M5. Gaussian sums and tensor trains](../papers/gaussian_tensor_trains/main.pdf) | [Rank search](PvBQP/TrainExtraRank.lean), [column extraction](PvBQP/TrainExtraPurity.lean), [the hybrid test](PvBQP/TrainExtraHybrid.lean) and [output error](PvBQP/TrainExtraReadout.lean). | Producing the required contractions and recognition outcomes for the actual gate sequence, including address enumeration and bit costs. |
| [M6. Mixed representations](../papers/mixed_representation/main.pdf) | [Cofactor energy](PvBQP/Frame.lean), [graph cuts](PvBQP/MixedExtraGraph.lean), [the two scalar sums](PvBQP/MixedExtraWalsh.lean) and [the growth estimate](PvBQP/MixedExtraGrowth.lean). | An explicit expander family, the network and dictionary estimates for the circuit states, and the general singular-value tail argument. |
| [M7. Hidden layouts](../papers/hidden_layout/main.pdf) | [Projection tests](PvBQP/Clauses.lean), [recovery of phase terms](PvBQP/Shape.lean), [the graph equivalence](PvBQP/Matching.lean) and [exclusion of the sign promise](PvBQP/TripleGap.lean). | Finding the primitive resolutions, assembling dual bases, encoding graphs as phase polynomials and proving the algorithmic and NP-completeness claims. |

## A shorter argument for the upper bound in M2A

For the cut comparison we can skip the symmetry correction. The interpolation matrix already agrees with the original matrix between distinct untouched blocks. Every entry across the cut lies between distinct blocks. Extend the restricted interpolation factors by zero to the touched rows and columns. Their product has rank at most $r$. Split the remaining discrepancy into its touched rows and the part of its touched columns left over. The two ranks add to at most the number of touched coordinates, bounded by $2kr$. This gives $(2k+1)r$ in [CutComparison](PvBQP/CutComparison.lean), starting from the stated factorization and coordinate count. The manuscript uses $(2k+2)r$ via the symmetric completion. The symmetric matrix is still useful for the quadratic phase.

## How to find an old M2 link

The original proof names are unchanged. The statement index uses the following within-paper positions, independent of the numbers printed in the PDFs.

| Original position | Current position |
|---|---|
| 2.1–2.17 | 2A.1–2A.17 |
| 2.18–2.42 | 2B.1–2B.25 |
| 2.43–2.45 | 2A.18–2A.20 |
| 2.46–2.51 | 2B.26–2B.31 |

## Reproduce

From the repository root, with elan installed, run

```sh
cd formal
lake exe cache get
lake build
python3 audit.py
```

[The root module](PvBQP.lean) groups the imports by paper. The toolchain and Mathlib are pinned to v4.33.0. To inspect one file after the build, run `lake env lean PvBQP/Reversal.lean`.

The audit asks Lean for the axioms of each public theorem. It permits `propext`, `Classical.choice` and `Quot.sound`. An admitted step would introduce `sorryAx` and fail the check. The audit cannot tell you whether the hypotheses match the paper.

To work on the index without running Lean, use `python3 audit.py --list`. It checks the theorem names, line numbers and manuscript rows. It checks the TeX locations too when the papers are present locally. After moving a theorem within its module, run `python3 audit.py --refresh --list` and review the changed links. When adding or removing a manuscript statement, update its paper's count in `audit.py` and the corresponding rows in the index.

The [workflow](../.github/workflows/lean.yml) requests the package build for pushes and pull requests changing this package or the manuscript sources. The independent [integer check](../research/cubic_walsh/check_reversal.py) enumerates the two relaxed labelings and checks that neither survives the reversal condition.
