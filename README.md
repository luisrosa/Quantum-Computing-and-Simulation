# Quantum Computing and Simulation

**When can we compute one observable without finding a small description of the state?**

For a concrete example, start with [M6, Proposition 3](papers/mixed_representation/main.pdf). On a specified family of cubic phases, evaluating a single Boolean polynomial at a known point gives the sign of a quantum overlap. Yet approximating the state to fixed error in the paper’s model can require exponentially many resources. The two parts of the approximation can even cancel each other. The lower bound has to handle that cancellation.

This repository contains eight research drafts by L. F. Rosario Freytes, their sources, implementations, finite checks and partial Lean 4 proofs. The papers study explicit input models for classical simulation. **P versus BQP remains open.**

[All eight papers and PDFs](papers/README.md) · [Literature and priority](literature/README.md) · [Preprint chronology](literature/PREPRINTS.md) · [Reproduction](REPRODUCING.md) · [Lean coverage](formal/README.md)

## Choose a starting point

| If you want to understand… | Start here |
|---|---|
| How to turn a signed sum into a tensor train, or certify that a rank bound fails | [M5 · Constructing the train](papers/gaussian_tensor_trains/README.md) |
| How an easy observable can coexist with a hard state approximation | [M6 · Coherent sums](papers/mixed_representation/README.md) |
| Why finding a change of basis can itself be difficult | [M7 · Paired layouts](papers/hidden_layout/README.md) |
| When cancellation can remove history bits while preserving every output | [M1 · Affine cancellation](papers/affine_cancellation/README.md) |
| How much precision is needed after exact partial summation | [M2A · Weighted sums](papers/weighted_quadratic/README.md) and [M2B · Pauli paths](papers/pauli_contraction/README.md) |
| What it costs to reconstruct an expectation when some evaluations fail | [M3 · Clifford reconstruction](papers/clifford_reconstruction/README.md) |
| How to reuse the same calculation to answer several probability queries | [M4 · Quadratic constraints](papers/quadratic_compatibility/README.md) |

## Try a finite example

From the repository root, with Python 3.10 or later, run

```sh
python3 research/cubic_walsh/check_reversal.py --repo
```

On the 20-vertex example in M7, the cubic constraints admit two assignments. Adding the reversal quadratics eliminates both. The script also checks all 593,775 candidate six-edge sets. The NP-completeness result concerns exact layout recognition. Its graph construction misses the large-overlap promise used in sign estimation.

See the [implementations](code/README.md), [small benchmarks](benchmarks/README.md) and [reproduction guide](REPRODUCING.md) for the other checks.

## Evidence and attribution

These are research drafts. The [attribution record](papers/LITERATURE.md) distinguishes established results, derivations, contributions and examples for every numbered statement. The [statement index](formal/STATEMENTS.md) links paper statements to specific declarations and records hypotheses and outstanding steps. A checked lemma can cover just one part of a paper proof.

OpenAI tools assisted with mathematical exploration, drafting, implementation, formalization and literature searches. Corrections, independent replications and earlier references are welcome. [How to contribute](CONTRIBUTING.md)

For a mathematical claim, cite the individual draft and statement using [BibTeX](papers/CITATIONS.bib). For software, use [CITATION.cff](CITATION.cff) and record the commit you ran.

## Licenses

Original code, tests, workflows and Lean proofs use [Apache 2.0](LICENSES/Apache-2.0.txt). Original manuscripts, figures, reviews and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See the [scope and attribution terms](LICENSE) for details.
