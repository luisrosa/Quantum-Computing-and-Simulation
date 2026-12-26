# Quantum Computing and Simulation

[Motivation](MOTIVATION.md) · [Eight papers](papers/README.md) · [Run the examples](examples/README.md) · [Reproduce the results](REPRODUCING.md) · [Proof coverage](formal/STATEMENTS.md)

**What information can a classical simulator discard without changing the outcome of the next experiment?**

Consider two circuits that give the same probability for every computational-basis output. In our [nine-qubit example](benchmarks/continuations/README.md), they agree on one parity expectation and twelve conditional probabilities. Apply one more Hadamard before reading the first qubit and the expectations of its $Z$ observable are $+1/16$ and $-1/16$. Storing just the output probabilities has lost a relative phase that the next gate can reveal.

## The physical question

Suppose the computer, its clock, its controls and its detectors all operate at a coarser scale than the dynamics that realize them. A distinction inaccessible to any direct measurement can still affect a later interaction. **Can quantum behavior emerge under these conditions?**

[Our motivation and two classical constructions](MOTIVATION.md) explain the conjecture. For simulation we can start with a specified quantum law and ask how a classical machine could reproduce every allowed sequence of observations, including feedback. Deriving the law from independent assumptions about the finer dynamics remains an open physical question.

## Try the experiment

From the repository root, run the [two small machines](examples/README.md) and the [continuation tests](benchmarks/continuations/README.md) with Python 3.10 or later. These examples use the standard library.

~~~sh
python3 examples/coarse_computer.py
python3 benchmarks/continuations/interfaces.py --check
python3 benchmarks/continuations/run.py --check
~~~

1. **Store a phase.** The first machine stores two parities. Measuring one disturbs the other. The second machine tracks signed paths. Of 64 equally likely random tapes, 36 yield `000` and four yield each other three-qubit outcome, exactly as the Born rule predicts. Its table doubles with each additional qubit.
2. **Change the final measurement.** The second command compares the thirteen requests above and the extra Hadamard. The amplitude methods start from the gates and reproduce both signs. The probability compiler receives the history polynomial directly.
3. **Allow feedback.** The last command measures a qubit and uses the record to choose the next gate. It compares the probabilities of complete records, including the first measurement. For these two preparations at a fixed width, remembering the phase choice costs one bit. The direct sampler shows how that bit changes the record.

The first command also compares two detectors that always report the same parity distribution. One preserves a superposition within each parity, and the other resolves both bits internally. After the same final gates, the two bits agree on 16 of 16 tapes in the first experiment and 8 of 16 in the second.

**What if the detector quietly saves one more bit?** In the [hidden-record experiment](research/hidden_records/README.md) each of two records is harmless on its own. Saving their XOR changes the probability of a later outcome by $1/2$. [M1, Appendix F](papers/affine_cancellation/main.pdf#page=22) tests whether the same cancellations preserve the joint state. [M4, Appendix C](papers/quadratic_compatibility/main.pdf#page=27) tests whether the accessible state changes after we discard the register. The [companion note](research/hidden_records/records.pdf) estimates the largest change across all continuations and shows how a phase can survive entirely in a correlation.

## Three ways through the [eight papers](papers/README.md)

| Question | Start here | Then read |
|---|---|---|
| Can we get one answer without approximating the state? | [M6](papers/mixed_representation/main.pdf), Proposition 3 and Theorem 5, for an overlap sign | [M3](papers/clifford_reconstruction/README.md) for values and derivatives, [M2A](papers/weighted_quadratic/README.md) for error bounds and [M2B](papers/pauli_contraction/README.md) for Pauli expectations |
| What can we reuse when the next instruction changes? | [M1](papers/affine_cancellation/main.pdf), Figure 1 and Section 4, for cancellation that preserves amplitudes | [M4](papers/quadratic_compatibility/README.md) for the cost of retaining amplitudes or sampling a distribution |
| How can we find a compact representation? | [M5](papers/gaussian_tensor_trains/README.md) for construction of tensor trains | [M7](papers/hidden_layout/README.md) for deciding whether two polynomials admit compatible coordinates |

**Can a simulator sample the right records without constructing the state?** [M6, Corollary 7](papers/mixed_representation/local_measurements.tex) gives local measurements whose outcomes a classical sampler generates exactly. Now require one substitute state, chosen before the measurement setting, to reproduce all these distributions to sufficiently small constant error. If we represent it by a sum of stabilizer states plus one matrix product state or binary tree tensor network on the physical wires, the number of terms or the bond dimension must grow exponentially. The [measurement checks](research/cubic_walsh/check_records.py) also show how another experiment recovers information absent from all these local laws.

In M6 the sign takes one polynomial evaluation given the graph and shift. Under a promise, even after an unknown dual linear change of variables, the left polynomial and the right constant term suffice. Averaging quadratic sums also estimates the overlap to any additive tolerance, even on dense graphs. On a different promised family, [M7, Section 7](papers/hidden_layout/main.pdf) computes the exact signed value from the same type of input. Both overlap algorithms use classical descriptions that fix the signs of the vectors. M6’s state approximation bound applies in the original physical coordinates and their permutations. All eight papers specify their own input assumptions. Whether classical computers can simulate general quantum circuits efficiently remains open, as does **P versus BQP**.

## Evidence and attribution

**Research direction.** Luis Fernando Rosario Freytes is the author of the eight papers. He proposed the [physical conjecture](MOTIVATION.md#the-conjecture) that quantum behavior can emerge when a computer, its controls and its detectors can resolve only part of their underlying dynamics. He also proposed turning the question around for classical simulation. Given a quantum experiment, can we design finer classical dynamics that reproduce every record available to the controller? He directed the investigation of which records must be preserved and what they cost to simulate.

**Circuits as words.** Rosario Freytes proposed framing the simulation problem in terms of a [language of gates](MOTIVATION.md#circuits-as-words). In this standard representation, each gate with its wire labels is a symbol and a circuit is a word. The question is which prefixes a simulator can treat as equivalent under every permitted continuation. [M5](papers/gaussian_tensor_trains/sections/06_exact_hybrid.tex) processes a gate sequence prefix by prefix. Other papers start from different inputs. For example, [M6](papers/mixed_representation/README.md) starts from a pair of phase polynomials.

**Mathematical development and writing.** Working from that direction, OpenAI’s GPT-6.3 Astra developed constructions and proof arguments and drafted much of the text. In [M6](papers/mixed_representation/README.md), for example, Astra developed the sparse elimination argument that controls cancellation between a stabilizer sum and a tensor network. Astra and other OpenAI tools also searched the literature, wrote implementations and tests, and formalized parts of the proofs in Lean. Each paper describes the division of work for its results.

**What has been checked.** The papers take their circuit and measurement rules as inputs. The physical conjecture remains open. The tests cover finite instances. The [Lean index](formal/STATEMENTS.md) lists the steps checked by the proof assistant, their hypotheses and the steps that remain on paper. For example, [M6’s local measurement bound](papers/mixed_representation/local_measurements.tex) has a paper proof and finite tests. Its proof uses the quantitative CCZ bound of [Labib and Russo, Theorem 1, public preprint](https://arxiv.org/abs/2612.22763v1).

The [statement directory](papers/STATEMENTS.md) links each printed result to its source and proof coverage. The [attribution record](papers/LITERATURE.md) distinguishes the results claimed here from prior work, derivations and examples. See the [literature review](literature/README.md) and [public preprint chronology](literature/PREPRINTS.md) for the comparisons.

[Implementations](code/README.md) · [Reproduction guide](REPRODUCING.md) · [Benchmarks](benchmarks/README.md) · [Contributing](CONTRIBUTING.md)

This revision is **QCS-2026.12.26-rc10**. Its [eight PDFs](https://github.com/luisrosa/Quantum-Computing-and-Simulation/tree/7710ad24e1b24a1f861106ea86939a7f72b7f11a/papers) are fixed by commit. For a mathematical claim, cite the individual draft and statement using [BibTeX](papers/CITATIONS.bib). For software, use [CITATION.cff](CITATION.cff) and record the commit you ran.

## Licenses

Original code, tests, workflows and Lean proofs use [Apache 2.0](LICENSES/Apache-2.0.txt). Original manuscripts, figures, reviews and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See the [scope and attribution terms](LICENSE) for details.
