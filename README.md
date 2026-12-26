# Quantum Computing and Simulation

**Which information must a classical simulator retain to answer a given quantum experiment, and what does it cost to find that information from the circuit?**

For a single decision, start with [M6, Theorem 5](papers/mixed_representation/main.pdf). For repeated queries, try [M4](papers/quadratic_compatibility/README.md). To see how the simulator constructs a representation, read [M5](papers/gaussian_tensor_trains/README.md).

## Can a classical machine see a quantum computer through its own instruments?

Give the machine a bit initialized to zero. Apply a Hadamard gate. A detector would now return zero or one with equal probability. Flip the phase and the odds stay exactly the same. Yet one more Hadamard turns the choice of whether to flip the phase into a perfectly readable bit. Where did that distinction survive?

Our starting conjecture is that quantum behavior can emerge when the computer, its controls and its measuring apparatus all operate at a coarser scale than the dynamics that realize them. Finer distinctions can influence a later interaction even when the machine has no way to read them directly.

We turn that conjecture into a design question. Can one set of classical update rules reproduce the records of every allowed experiment, including experiments that change course after a measurement? **What does it cost to produce the next record?**

[Read the motivation and two constructions](MOTIVATION.md) · [Run the examples](examples/README.md) · [Browse all eight papers](papers/README.md)

## Try the experiment

Run from the repository root with Python 3.10 or later. The example uses only the standard library.

```sh
python3 examples/coarse_computer.py
```

The first machine stores two parities. Reading one disturbs the other. The second machine follows three wires through a controlled phase flip and counts all 64 possible random tapes. Eight ordinary paths arrive at each output. After interference the detector must report `000` on 36 tapes and each other address on four. The machine does this exactly, at the cost of a table that doubles with each added wire.

[Try the same prefix with feedback](benchmarks/continuations/README.md). Two preparations agree on every terminal probability. Measuring one wire and choosing a later gate from its record separates them. The experiment checks every record on small circuits, then measures when repeated probability queries pay for finding a reusable description.

## What do we really have to compute?

If we only want one number, can we avoid that table? [M6, Proposition 3](papers/mixed_representation/main.pdf) gives a sharp example. On a specified family, one polynomial evaluation gives the sign of a quantum overlap. Theorem 5 goes further. Even in unknown dual bases the left coefficient list and one bit from the right suffice on the promised family. In the original physical coordinates, approximating the state to fixed error can still require exponentially many resources in the paper’s representation model.

The eight papers pursue different parts of this question. Each can be read independently.

| What the experiment requires | Where to start |
|---|---|
| Preserve interference while eliminating histories, then answer repeated probability queries | [M1 · Affine cancellation](papers/affine_cancellation/README.md) and [M4 · Quadratic constraints](papers/quadratic_compatibility/README.md) |
| Compute one expectation with a controlled error budget | [M2A · Weighted sums](papers/weighted_quadratic/README.md), [M2B · Pauli paths](papers/pauli_contraction/README.md) and [M3 · Clifford reconstruction](papers/clifford_reconstruction/README.md) |
| Construct a compact state description or determine what it cannot do | [M5 · Tensor trains](papers/gaussian_tensor_trains/README.md) and [M6 · Coherent sums](papers/mixed_representation/README.md) |
| Find the coordinates that make a calculation tractable | [M7 · Paired layouts](papers/hidden_layout/README.md) |

The physical conjecture motivates the work. The papers prove results under explicit mathematical assumptions. A general efficient classical emulator remains open, as does **P versus BQP**.

## Evidence and attribution

Luis Fernando Rosario Freytes proposed the starting conjecture and the strategy of applying it to classical emulation. He is the author of the eight research drafts. OpenAI tools assisted with mathematical exploration, formalization, implementation, drafting and literature searches.

The [literature review](literature/README.md) and [public preprint chronology](literature/PREPRINTS.md) document the comparisons. The [attribution record](papers/LITERATURE.md) assigns credit for each numbered statement. The [statement directory](papers/STATEMENTS.md) joins the printed theorem numbers to stable keys, sources, credit and proof scope. The [Lean index](formal/STATEMENTS.md) identifies the parts of each proof checked so far. Formal coverage is partial.

[Implementations](code/README.md) · [Reproduction guide](REPRODUCING.md) · [Benchmarks](benchmarks/README.md) · [Contributing](CONTRIBUTING.md)

This revision is **QCS-2026.12.25-rc1**. Its [eight PDFs](https://github.com/luisrosa/Quantum-Computing-and-Simulation/tree/91f3c01baae0bcefefd94d19dc9e11c6a7eb4ad6/papers) are fixed by commit. For a mathematical claim, cite the individual draft and statement using [BibTeX](papers/CITATIONS.bib). For software, use [CITATION.cff](CITATION.cff) and record the commit you ran.

## Licenses

Original code, tests, workflows and Lean proofs use [Apache 2.0](LICENSES/Apache-2.0.txt). Original manuscripts, figures, reviews and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See the [scope and attribution terms](LICENSE) for details.
