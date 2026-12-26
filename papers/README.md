# Eight questions about quantum circuit simulation

L. F. Rosario Freytes · Research drafts · 25 December 2026

A circuit prepares a state on a hundred qubits. We want one number. Do we need a short description of the state to compute it?

Start with [M5](gaussian_tensor_trains/main.pdf). Given a signed sum, we try to build a tensor train without writing out the vector. If an exact rank cap fails, the algorithm returns a minor that proves it. Then read [M6](mixed_representation/main.pdf). Even when a sum of two representation types fails to approximate the state economically, one polynomial evaluation can give the sign of the requested overlap. [M7](hidden_layout/main.pdf) asks what it costs to recognize a useful choice of coordinates in the first place.

The remaining papers ask where to spend computation on the way to one expectation or many output probabilities. Each states its own input assumptions. The general P versus BQP question remains open.

[Citations](CITATIONS.bib) · [Literature and priority](../literature/README.md) · [Reproduction](../REPRODUCING.md)

## Pick the question

The numbers identify the papers. You can start with any row. Each manuscript includes its definitions and derivations and cites the external results it uses. No project notes are required. The [attribution record](LITERATURE.md) assigns credit for every numbered statement.

| Paper | Question | Further reading |
|---|---|---|
| [M1 · Affine cancellation](affine_cancellation/main.pdf) | Two histories cancel at the same output. Can we write the surviving histories with fewer bits and the right normalization? | [Source](affine_cancellation/main.tex) · [Review](affine_cancellation/REVIEW.md) · [Checks](affine_cancellation/README.md) |
| [M2A · Weighted quadratic sums](weighted_quadratic/main.pdf) | How far should we sum exactly before switching to an additive estimate? | [Source](weighted_quadratic/main.tex) · [Review](weighted_quadratic/REVIEW.md) · [Checks](weighted_quadratic/README.md) |
| [M2B · Clifford+T circuit expectations](pauli_contraction/main.pdf) | What can we discard when we only need one Pauli expectation? | [Source](pauli_contraction/main.tex) · [Review](pauli_contraction/REVIEW.md) · [Checks](pauli_contraction/README.md) |
| [M3 · Clifford reconstruction](clifford_reconstruction/main.pdf) | When some evaluations fail, how much can the remaining values and derivatives tell us? | [Source](clifford_reconstruction/main.tex) · [Review](clifford_reconstruction/REVIEW.md) · [Checks](clifford_reconstruction/README.md) |
| [M4 · Quadratic compatibility](quadratic_compatibility/main.pdf) | Which quadratic tests do we have to expand, and what work can we reuse when we sample the output one bit at a time? | [Source](quadratic_compatibility/main.tex) · [Review](quadratic_compatibility/REVIEW.md) · [Checks](quadratic_compatibility/README.md) |
| [M5 · Gaussian sums and tensor trains](gaussian_tensor_trains/main.pdf) | Given a sum of binary Gaussian functions and a wire order, can we build a small train or certify that an exact rank cap fails? | [Source](gaussian_tensor_trains/main.tex) · [Review](gaussian_tensor_trains/REVIEW.md) · [Checks](gaussian_tensor_trains/README.md) |
| [M6 · Approximating cubic phase states](mixed_representation/main.pdf) | How expensive can the state be to approximate when we can already decide the sign? | [Source](mixed_representation/main.tex) · [Review](mixed_representation/REVIEW.md) · [Checks](mixed_representation/README.md) |
| [M7 · Hidden rectangular layouts](hidden_layout/main.pdf) | Given two cubics in paired coordinates, can we tell whether a change of dual bases puts them in the required form? | [Source](hidden_layout/main.tex) · [Review](hidden_layout/REVIEW.md) · [Checks](hidden_layout/README.md) |

## Where to look closely

- **M2A.** Read the opening example and Theorem 6.2 together. Sections 5 and 6 explain what survives an exact prefix and how that changes the error budget.
- **M2B.** Start with the four rotations that cancel on the first page. Figure 1 shows how two constraints can force an equality. Appendix C derives the estimates used for Fourier evaluation. The two papers overlap in the supporting quadratic estimates. Each includes the case it uses.
- **M3 and M4.** Count the work needed to get the samples in M3. In M4, compare expanding the tests directly with doing the setup once for many queries.
- **M5 and M6.** The last figure in M5 shows why small losses at individual projections need care. In M6, check the cancellation argument in Lemma 2 separately from the finite-error estimate imported from Labib and Russo. The latter is a recent preprint.
- **M7.** Check the equivalence in Theorem 3.1 against the 20-vertex example in Section 6. The reduction is about recognizing a layout without a promise. Corollary 6.2 explains why the graph reduction misses the large-overlap case.

These are research drafts. The review files explain the proof steps and the closest prior results. See the [implementations](../code/README.md) and [Lean statement index](../formal/STATEMENTS.md). The index records which parts of each argument have been formalized. Coverage is partial.

## Rebuild the PDFs

Use Python 3.10 or newer and a full installation of TeX Live. Run these commands from the directory containing this folder. The first builds all eight. The second illustrates how to build just one.

```sh
python3 papers/build.py
python3 papers/build.py pauli_contraction
```

Each build takes only the TeX files in the chosen paper's directory, compiles them in a fresh temporary directory and writes a PDF under `build/standalone/`. To share a single paper with its build script, copy `papers/build.py` and that paper's folder under `papers/`. All figures and references are in the TeX sources. The optional implementation tests in the guides run from this repository.
