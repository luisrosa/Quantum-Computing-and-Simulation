# Affine cancellation and normalized quotients of quantum histories

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

We reduce a history twice with one affine involution. First we restrict to the fixed points, then we identify surviving copies that must carry the same sign. [Theorem 3.1](main.pdf) starts with an affine involution that preserves the output and reverses signs away from its fixed points. If the phase has zero correlation with every nonzero shift in the endpoint kernel, a displacement of rank `r` removes `2r` history variables. The quotient keeps every normalized amplitude and inherits the correlation condition.

## Reading route

Sections 1–3 give the model and the quotient. Section 4 characterizes rank one and gives a recognizer for separated rank-three blocks. The five-variable example shows why looking for a single common-radical direction can miss a valid reduction. Section 5 gives a limit in the other direction. For `Tr(a b³)` in odd field dimension at least five, the output is a point mass but no productive global affine move exists in the displayed coordinates.

Section 6 uses exact prefix masses to sample a normalized cubic history. With hidden dimension `d`, one `t`-bit draw and at most `(rank(A)+1) * 2**d` quadratic Gauss calls suffice, including the normalization check. The appendices cover Gauss sums, field calculations, an exact-counting example, and implementation details. See the [source](main.tex) and [results and attribution](REVIEW.md).

## Read and reproduce

Run all commands from the repository root. Python 3.10 or later is sufficient; the code has no third-party dependencies.

```bash
python3 papers/build.py affine_cancellation
python3 tests/affine_cancellation/test_cancellation.py --json papers/affine_cancellation/verification.json
python3 benchmarks/affine_cancellation/run_scaling.py
python3 code/affine_cancellation/cancellation.py --demo --blocks 16
```

The build writes `build/standalone/affine_cancellation/main.pdf`. The test result is generated from the tests actually executed, including their names and outcome. The benchmark writes raw timing rows to `benchmarks/affine_cancellation/scaling.json` and `scaling.csv`.

## What is implemented

The backend is `code/affine_cancellation/cancellation.py`. It uses squarefree ANF polynomials and binary Gaussian elimination; quotient construction does not enumerate histories.

The manuscript assigns degree zero to the zero polynomial. `BooleanPolynomial.degree` returns **`-1` for the zero polynomial as an implementation sentinel**, distinguishing an empty ANF from the constant one. These conventions accept the same inputs in every degree-at-most-`D` interface used here.

| Interface | Input and output | Exact scope |
|---|---|---|
| `extract_real_history` | An `H/Z/CZ/CCZ` gate list and basis input become a cubic phase and affine endpoint map. | One coordinate per Hadamard; balance follows from the manuscript's induction. |
| `apply_affine_cancellation` | A phase, endpoint map, and supplied affine involution become a verified quotient with reconstruction data. | Checks algebraic identities and direct fixed-phase descent; cubic public interface. |
| `apply_sequence` | A history and supplied productive certificates become a terminal history and all reduction records. | At most `floor(t/2)` productive steps; no discovery guarantee. |
| `find_rank_one_certificate` | A history becomes a rank-one certificate or `None`. | Complete for balanced cubic inputs by the common-radical characterization. |
| `find_separated_rank_three_certificate` | An unannotated phase and endpoint map become one recognized core certificate or `None`. | Complete for separated coordinate-permuted copies of the displayed six-variable core, subject to the endpoint condition. |
| `reduce_separated_blocks` | Repeatedly recognizes, verifies, and removes those cores. | Does not recognize arbitrary affine coordinate mixing or arbitrary rank-three involutions. |
| `evaluate_terminal_parity` | A terminal history and output parity become an exact `Fraction`. | Uses `2**dim(K)` quadratic Gauss calls, includes the affine endpoint sign, and raises on an exceeded work cap. |
| `endpoint_mass_numerator` | Affine conditions on output bits become the integer mass multiplied by `2**t`. | At most `2**dim(K)` Gauss calls; exact zero for inconsistent conditions. |
| `sample_terminal_endpoint` | A normalized terminal history and a source of uniform bit strings become an exact endpoint sample. | Checks normalization and the full Gauss-call cap before randomness; one `t`-bit draw, no rejection loop, and at most `(rank(A)+1)*2**dim(K)` Gauss calls. |

## Interpreting the results

The mathematical quotient theorem applies at any fixed phase degree `D`; the public cancellation/history implementation currently accepts cubic phases. An arbitrary coefficient list is **not** automatically certified balanced. For such an input, passing the direct descent check still certifies the amplitude identity, while balance inheritance requires the stated hypothesis.

Ranks two and three strictly extend **common-radical deletion**, as shown by explicit examples whose common cubic radical is zero. The comparison concerns a first rank-one step before any branching. A supplied rank-`r` shear can also be handled in at most `2**r` branches. The Gold obstruction applies to the affine cancellation rule and survives affine relabelings of the history with the endpoint map transported along them. Its output is elementary, and a polynomial-size nonlinear arithmetic map performs complete cleanup.

The code verifies supplied affine certificates and discovers two precisely stated kinds of moves. It does not search all rank-two or rank-three candidates and does not promise an efficient terminal readout for arbitrary circuits. Positive survivors alone can still encode exact Boolean counting. Exact probability evaluation and constant-gap decision are kept separate throughout.

## Recorded verification

The [current verification record](verification.json) reports **26 successful test groups**, including four exact sampling groups. The separated-family benchmark reaches 16 blocks, 96 history variables, and 48 hidden variables. It discovers and verifies all 16 rank-three moves and returns exact final parity one. Independent small examples compare every endpoint amplitude before and after quotienting; finite Gold tests check field dimensions five and seven. A separate exact Gauss test handles 80 variables by elimination.

These finite computations check normalization, signs, offsets, code paths, and explicit examples. The manuscript supplies the mathematical proofs. The timings measure discovery and reduction on the stated family. They give no relative speed ranking of symbolic path-sum rewriters.
