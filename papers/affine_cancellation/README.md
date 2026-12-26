# Affine cancellation and normalized quotients of quantum histories

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Chronology review](../../literature/M1-chronology.md) · [Formal scope](../../formal/STATEMENTS.md)

**When is rank-one search complete?** For a basis input to a circuit over `H/Z/CZ/CCZ`, record one history bit per Hadamard. [Theorem E.1](main.pdf) factors any productive endpoint-preserving affine cancellation of displacement rank $r$ into $r$ rank-one reductions with exactly the same surviving classes. Every maximal sequence of such moves from that input gives one terminal history up to affine relabeling preserving phase and endpoint. A representative can be computed in polynomial time. Its hidden dimension can still be arbitrarily large.

Section 4.3 gives two presentations of the same circuit. The literal history admits eight rank-one reductions. Contracting a reversible block first gives a six-bit history whose only productive endpoint-preserving affine cancellation has rank three. The difference is a simultaneous mixed-difference identity that the literal history retains.

The proof starts with the normalized quotient in Theorem 3.1. For signs orthogonal under hidden translations, an affine involution preserving the output and reversing signs away from fixed points removes $2r$ variables. Restricting to fixed points removes $r$, and identifying equal signs on each surviving displacement coset removes another $r$. The quotient preserves every amplitude and inherits orthogonality.

## Reading route

Sections 1–3 give the model and the quotient. Section 4 characterizes rank one, states the factorization and confluence theorem beside two presentations of the same circuit, and gives a recognizer for disjoint rank-three blocks. On general balanced presentations the five-variable example shows how a search for a common-radical direction can miss a valid reduction. Appendix E rules this out on literal histories. Section 5 gives a limit in the other direction. For `Tr(a b³)` in odd field dimension at least five, the output is a point mass but no productive endpoint-preserving affine move exists in the displayed coordinates.

Section 6 uses exact prefix masses to sample a normalized cubic history. With hidden dimension `d`, one `t`-bit draw and at most `(rank(A)+1) * 2**d` quadratic Gauss calls suffice, including the normalization check. Section 7 closes with a family of terminal histories whose output is easy to sample. The appendices cover Gauss sums, field calculations, an exact-counting example, implementation details and the chronological factorization theorem. See the [source](main.tex) and [results and attribution](REVIEW.md).

A later circuit on the output wires sees the same state. If another register tags a history, that register belongs in the endpoint whenever its state can affect a later experiment. Section 2 gives a two-bit counterexample to cancelling across endpoints.

[Appendix F](sections/13_records.tex) considers a register that coherently accumulates linear parities $Tu$. Balance is equivalent to normalization for every such register. If a sequence of reductions identifies directions $L$, the discarded part of the joint output vector, with the original normalization, has squared norm $1-2^{-\mathrm{rank}(T|_L)}$. This tests reuse of that sequence with the register present. Equality of the state after discarding the register requires a separate test.

## Read and reproduce

The [affine checks](../../tests/examples/check_m1.py) and [circuit comparisons](../../tests/examples/check_histories.py) independently test the reductions and output probabilities.

Run all commands from the repository root. Python 3.10 or later is sufficient. The code has no third-party dependencies.

```bash
python3 papers/build.py affine_cancellation
python3 -B tests/examples/check_m1.py
python3 -B tests/examples/check_histories.py
python3 -B -m unittest discover -s tests/affine_cancellation
python3 benchmarks/affine_cancellation/run_scaling.py
python3 code/affine_cancellation/cancellation.py --demo --blocks 16
```

The build writes `build/standalone/affine_cancellation/main.pdf`. Discovery runs both test modules. To reproduce the original module's [verification record](verification.json), run `python3 tests/affine_cancellation/test_cancellation.py --json build/verification-m1.json`. The benchmark writes `scaling.json` and `scaling.csv` under `build/benchmarks/affine_cancellation/` by default. Pass `--refresh` to replace the [tracked baseline](../../benchmarks/affine_cancellation/scaling.json). The JSON stores the exact permutation of every instance, its seed, the command, Python version and platform. Compare deterministic counts across machines. Timings vary.

## What is implemented

The backend is `code/affine_cancellation/cancellation.py`. It uses squarefree ANF polynomials and binary Gaussian elimination. Quotient construction does not enumerate histories.

The manuscript assigns degree zero to the zero polynomial. `BooleanPolynomial.degree` returns **`-1` for the zero polynomial as an implementation sentinel**, distinguishing an empty ANF from the constant one. These conventions accept the same inputs in every degree-at-most-`D` interface used here.

| Interface | Input and output | Exact scope |
|---|---|---|
| `extract_real_history` | An `H/Z/CZ/CCZ` gate list and basis input become a cubic phase and affine endpoint map. | One coordinate per Hadamard; balance follows from the manuscript's induction. |
| `apply_affine_cancellation` | A phase, endpoint map, and supplied affine involution become a verified quotient with reconstruction data. | Checks algebraic identities and direct fixed-phase descent; cubic public interface. |
| `apply_sequence` | A history and supplied productive certificates become a terminal history and all reduction records. | At most `floor(t/2)` productive steps; no discovery guarantee. |
| `find_rank_one_certificate` | A history becomes a rank-one certificate or `None`. | Complete for balanced cubic inputs by the common-radical characterization. |
| `mixed_difference_test` | Returns successive directions, or a nonzero hidden subspace witnessing failure. | Decides Appendix E's condition for every cubic input. Failure alone says nothing about balance. |
| `factor_affine_certificate` | A history and one specified productive certificate become a replayable sequence of rank-one factors. | Requires the simultaneous condition. Gives the same surviving cosets as the supplied move, including phase and endpoint. |
| `reduce_chronological` | Returns replayable rank-one moves and a terminal representative. | Requires the test to pass. The terminal class is unique up to affine isomorphism for that input. |
| `find_separated_rank_three_certificate` | An unannotated phase and endpoint map become one recognized core certificate or `None`. | Complete for separated coordinate-permuted copies of the displayed six-variable core, subject to the endpoint condition. |
| `reduce_separated_blocks` | Repeatedly recognizes, verifies, and removes those cores. | Does not recognize arbitrary affine coordinate mixing or arbitrary rank-three involutions. |
| `evaluate_terminal_parity` | A terminal history and output parity become an exact `Fraction`. | Uses `2**dim(K)` quadratic Gauss calls, includes the affine endpoint sign, and raises on an exceeded work cap. |
| `endpoint_mass_numerator` | Affine conditions on output bits become the integer mass multiplied by `2**t`. | At most `2**dim(K)` Gauss calls. Returns exact zero for inconsistent conditions. |
| `sample_terminal_endpoint` | A normalized terminal history and a source of uniform bit strings become an exact endpoint sample. | Checks normalization and the full Gauss-call cap before randomness. Uses one `t`-bit draw, no rejection loop, and at most `(rank(A)+1)*2**dim(K)` Gauss calls. |

### Comparing a supplied move with its factors

Call `direct = apply_sequence(history, [certificate])` and `split = factor_affine_certificate(history, certificate)`. Both return a `SequenceReduction`. The second result uses the successive quotient coordinates of `apply_sequence(history, split.certificates)`. The coordinates of `direct.history` and `split.history` may differ. Starting at a terminal coordinate, call `step.lift_history` in reverse order through `split.reductions` to return to the original input. Setting each fiber bit to zero picks one representative. Varying the bits recovers exactly one original displacement coset. The tests compare the resulting partitions, phases and endpoints on all 108 valid moves enumerated in the five small chronological examples and their reachable quotients.

## Interpreting the results

The mathematical quotient theorem applies at any fixed phase degree `D`. The implementation currently accepts cubic phases. An arbitrary coefficient list is **not** automatically certified balanced. For such an input, passing the direct descent check still certifies the amplitude identity, while balance inheritance requires the stated hypothesis.

On general balanced presentations, ranks two and three strictly extend **common-radical deletion**, as shown by explicit examples whose common cubic radical is zero. The comparison concerns a first rank-one step before any branching. A supplied rank-`r` shear can also be handled in at most `2**r` branches. The Gold obstruction applies to the affine cancellation rule and survives affine relabelings of the history with the endpoint map transported along them. Its output is elementary, and a polynomial-size nonlinear arithmetic map performs complete cleanup.

The code verifies supplied affine certificates and discovers two precisely stated kinds of moves. It does not search all rank-two or rank-three candidates and does not promise an efficient terminal readout for arbitrary circuits. Positive survivors alone can still encode exact Boolean counting. Exact probability evaluation and constant-gap decision are kept separate throughout.

## Recorded verification

The [original module's verification record](verification.json) reports 26 successful test groups, including four exact sampling groups. [Four more groups](../../tests/affine_cancellation/test_chronology.py) bring discovery to **30 tests**. They compare the polynomial condition to a full subspace search on 200 small cases, check arbitrarily extensible terminal examples, and enumerate 388,912 affine candidates across five literal examples and their reachable quotients.

The same reversible block has different affine moves in its two presentations. The test expands each CNOT and Toffoli between Hadamard layers and checks all eight amplitudes independently.

| Presentation | History bits | Hidden bits | Cubic radical dimension | Steps to zero bits |
|---|---:|---:|---:|---|
| Literal | 16 | 13 | 9 | Eight of rank one |
| Contracted | 6 | 3 | 0 | One of rank three |

The separated-family benchmark reaches 16 blocks, 96 history variables, and 48 hidden variables. It discovers and verifies all 16 rank-three moves and returns exact final parity one. Independent small examples compare every endpoint amplitude before and after quotienting. Finite Gold tests check field dimensions five and seven. A separate exact Gauss test handles 80 variables by elimination.

These finite computations check normalization, signs, offsets, code paths, and explicit examples. The manuscript supplies the mathematical proofs. The timings measure discovery and reduction on the stated family. They give no relative speed ranking of symbolic path-sum rewriters.
