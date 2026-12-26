# Eight questions about quantum circuit simulation

L. F. Rosario Freytes · Research drafts · 26 December 2026

[Why we study these questions](../MOTIVATION.md) · [Author and AI contributions](../README.md#evidence-and-attribution) · [Run the two machines](../examples/README.md) · [Citations](CITATIONS.bib) · [Literature and priority](../literature/README.md) · [Reproduction](../REPRODUCING.md)

The same circuit can pose very different problems. A detector might have to produce a sample, a controller might need the probability of its next observation, or we might only want the sign of one expectation. The cost depends on which distinctions the next operation can use.

The [continuation experiment](../benchmarks/continuations/README.md) gives a common example. Two preparations have identical output probabilities. An extra gate reveals a relative phase. The papers ask what information each computation needs, whether we can find it and how much work the answer costs.

For a first reading, start with **M6** for the cost of reproducing a measurement, **M1 and M4** for repeated queries, or **M5** for construction of a representation. Use the [statement directory](STATEMENTS.md) to look up the printed theorem number, source, attribution and scope of the corresponding Lean proof.

## Pick the question

The numbers identify the papers. You can start with any row. Each manuscript includes its definitions and derivations and cites the external results it uses. The [attribution record](LITERATURE.md) assigns credit for every numbered statement.

| Paper | Question | Further reading |
|---|---|---|
| [M1 · Affine cancellation](affine_cancellation/main.pdf) | Two histories cancel at the same output. Can we write the surviving histories with fewer bits and the right normalization? | [Source](affine_cancellation/main.tex) · [Review](affine_cancellation/REVIEW.md) · [Checks](affine_cancellation/README.md) |
| [M2A · Weighted quadratic sums](weighted_quadratic/main.pdf) | How far should we sum exactly before switching to an additive estimate? | [Source](weighted_quadratic/main.tex) · [Review](weighted_quadratic/REVIEW.md) · [Checks](weighted_quadratic/README.md) |
| [M2B · Clifford+T circuit expectations](pauli_contraction/main.pdf) | What can we discard when we only need one Pauli expectation? | [Source](pauli_contraction/main.tex) · [Review](pauli_contraction/REVIEW.md) · [Checks](pauli_contraction/README.md) |
| [M3 · Values and derivatives](clifford_reconstruction/main.pdf) | When some evaluations fail, how much can the remaining values and derivatives tell us? | [Source](clifford_reconstruction/main.tex) · [Review](clifford_reconstruction/REVIEW.md) · [Checks](clifford_reconstruction/README.md) |
| [M4 · Quadratic constraints and sampling](quadratic_compatibility/main.pdf) | Which quadratic tests do we have to expand, and what work can we reuse when we sample the output one bit at a time? | [Source](quadratic_compatibility/main.tex) · [Review](quadratic_compatibility/REVIEW.md) · [Checks](quadratic_compatibility/README.md) |
| [M5 · Quadratic phases and tensor trains](gaussian_tensor_trains/main.pdf) | Given a sum of quadratic phases on affine subspaces and a wire order, can we build a small train or certify that an exact rank cap fails? | [Source](gaussian_tensor_trains/main.tex) · [Review](gaussian_tensor_trains/REVIEW.md) · [Checks](gaussian_tensor_trains/README.md) |
| [M6 · Approximating cubic phase states](mixed_representation/main.pdf) | How expensive can the state be to approximate when we can already decide the sign? | [Source](mixed_representation/main.tex) · [Review](mixed_representation/REVIEW.md) · [Checks](mixed_representation/README.md) |
| [M7 · Compatible decompositions](hidden_layout/main.pdf) | Given two cubics in paired coordinates, can we tell whether a change of dual bases puts them in the required form? | [Source](hidden_layout/main.tex) · [Review](hidden_layout/REVIEW.md) · [Checks](hidden_layout/README.md) |

## What each result needs

| Paper | Supplied input | Required structure | Output | Main cost parameters |
|---|---|---|---|---|
| M1 | Gate list and basis input | Literal Hadamard history for completeness of rank-one search | Reduced history preserving endpoint amplitudes | Circuit size for reduction, remaining hidden dimension for sampling |
| M2A | Quadratic phase, equations, block tables, order and cut | Stated independence or attenuation bounds | Exact sum or certified interval | Prefix transitions, suffix calls and precision |
| M2B | Clifford+T circuit and Pauli observable | Grouped constraints derived from the circuit | Exact expectation or smallness certificate | Deficit and requested precision |
| M3 | Rotation word, Pauli observable and grid | A certified set of surviving values or derivatives | Interval for one expectation | Degree, order, attempted nodes, expansion cap and precision |
| M4 | Phase and constraint coefficients | For the output compiler, a cubic phase quadratic on each hidden fiber | Reusable masses and samples | Polarization rank and slice defects |
| M5 | Signed sum, physical order and bond caps | Fixed field and explicit terms | Train, error certificate or exact rank witness as applicable | Term count, ranks and tolerance |
| M6 | Graph and shift, or left coefficients and right constant | Graph-pair promise for hidden coordinates | Overlap sign or additive estimate | Width and inverse tolerance |
| M7 | Both polynomials for recognition, or left polynomial and right constant for readout | Full path-pair promise for the latter | Layout decision or exact signed overlap | Register constraints for recognition, width for readout |

## Where to look closely

- **M1.** Section 4 compares two presentations of one circuit. Theorem E.1 proves when rank-one steps suffice. Section 7 shows why a unique terminal class can still have many hidden bits.
- **M2A and M2B.** The independent-block estimates in M2A and M2B Appendix C share a derivation. The two applications use it differently. In M2A, compare the sufficient precision before and after summing a prefix. In M2B, follow the $X,Y,X$ rotations in Figure 1. Intersecting the tests forces $u=0$. Theorem 3.8 either bounds the entire expectation or returns it exactly. Appendices C.1 and D give the Gauss sums and Pauli signs.
- **M3.** The four-qubit example separates values from derivatives under one evaluation rule. Compare the direct runs at their stated budgets. Appendix C gives the implementation details.
- **M4.** Distinguish finding a subspace of low-rank forms on one slice from constructing the entire output distribution. The final feedback experiment shows when probabilities alone cease to suffice.
- **M5.** A nonsingular minor can rule out an exact bond cap. A failed approximate conversion has a narrower meaning. The last figure illustrates the difference between one projection and a sequence of projections.
- **M6.** Compare Proposition 3 with Theorem 5 to see which inputs the sign requires. The numerical lower bound in Theorem 4 uses [Labib and Russo’s public preprint, version 1](https://arxiv.org/abs/2612.22763v1). Corollary 6 estimates the signed value by averaging quadratic sums. Corollary 7 contrasts exact sampling with the cost of a common state for local measurements. Appendix B gives the alternative direct-sum argument for the sign.
- **M7.** Figure 1 and the integer certificate in Section 6 separate one failed choice from nonexistence. Corollary 6.2 explains why the graph reduction misses the large-overlap case. Theorem 7.1 recovers the exact signed overlap on a path family from just one polynomial and the right constant at known width. Appendix A proves the collision formula.

These are research drafts. The review files explain the proof steps and the closest prior results. See the [implementations](../code/README.md) and [Lean statement index](../formal/STATEMENTS.md). The index records which parts of each argument have been formalized. Coverage is partial.

### When a private detector keeps a parity

[M1, Appendix F](affine_cancellation/sections/13_records.tex) computes the mass lost if cancellation ignores a record. [M4, Appendix C](quadratic_compatibility/sections/10_records.tex) decides whether a specified record preserves all subsequent experiments and proves hardness for optimizing which parities to retain. The [supplement](../research/hidden_records/records.pdf) quantifies the effect using trace distance. Its algorithm needs classical access to entries and endpoint samples.

## Rebuild the PDFs

Use Python 3.10 or newer and a full installation of TeX Live. Run these commands from the directory containing this folder. The first builds all eight. The second illustrates how to build just one.

```sh
python3 papers/build.py
python3 papers/build.py pauli_contraction
```

Each build takes only the TeX files in the chosen paper's directory, compiles them in a fresh temporary directory and writes a PDF under `build/standalone/`. To share a single paper with its build script, copy `papers/build.py` and that paper's folder under `papers/` and invoke the builder with its folder name. All figures and references are in the TeX sources. The optional implementation tests in the guides run from this repository.
