# Which intermediate records change a circuit?

Apply two Hadamards to each of two data qubits, a CCZ on those qubits and a probe, then two more Hadamards on each data qubit. Start the data at zero and the probe at $|+\rangle$. Let $p,q$ denote the data values halfway through the first and second pairs of Hadamards. Accumulate the indicated parities of $w=p+q$ in the **same clean register**, with no intermediate measurement, then discard it.

| Register | Read probe immediately, probability of 1 | Apply H before reading, probability of 1 |
|---|---:|---:|
| None or either bit alone | 1/2 | 0 |
| Both bits | 1/2 | 1/4 |
| Their XOR | 1/2 | 1/2 |

A change of experiment reveals a difference invisible in the terminal probabilities. The [M1 appendix](../../papers/affine_cancellation/sections/13_records.tex) tests when a reduction still represents the joint vector. The [M4 appendix](../../papers/quadratic_compatibility/sections/10_records.tex) tests what changes when the register is inaccessible. The [implementation](../../code/controlled_contraction/record_test.py) takes the original phase and compiled slices as input.

## How large a difference can any continuation see?

The [supplement](records.pdf) ([source](records.tex)) gives two estimates. With the unrecorded sampler and exact entries, we estimate the failure probability $\delta$ of the inverse test. For these histories the trace distance $D$ satisfies $\sqrt{\delta}/2\le D\le\sqrt{\delta}$. It equals the largest change in an event probability over unrestricted measurements. A restricted set of continuations can reveal less. With samples from both terminal laws and access to the matrix entries, the largest singular value of an independently sampled row and column block estimates trace distance with mean squared error at most $32/n$ for $n$ draws per side. If the laws coincide, one sampler suffices. Otherwise count the second compilation as well. The test compares full weighted blocks with 225 dense spectra, including 16 cases where a record enlarges the support.

The last three sections treat feedback, classical memory without a shared random seed and a separate calibration question for finite two-port tests. These proofs and the new M1 and M4 statements have no Lean verification.

## Run the checks

From the repository root with Python 3.10 or newer and assertions enabled, run

~~~sh
python3 -B research/hidden_records/run_checks.py
~~~

The six checks use the standard library. The runner compares their complete output with [results.txt](results.txt). The separate trace-distance experiment uses `python3 -B research/hidden_records/check_distance.py`.

## Use the compiler

Rows of $L$ are integer masks on hidden bits. The least significant bit selects the first coordinate. A phase is a set of monomial masks with hidden bits first, then output bits. Here the two possible pairings of four hidden bits depend on one output bit. Each of the first two coordinate rows preserves the state and recording both changes it.

~~~python
import sys
from fractions import Fraction

sys.path.insert(0, "code/controlled_contraction")
from controlled_output_law import compile_fiber_law
from record_test import test_record

# At z=0 use k1*k2+k3*k4. At z=1 use k1*k3+k2*k4.
law = compile_fiber_law(4, 1, frozenset((3, 12, 19, 28, 21, 26)))
for row in (1, 2):
    assert test_record(law, [row], assume_balanced=True).unchanged_state

result = test_record(law, [1, 2], assume_balanced=True)
assert result.terminal_tv == 0 and not result.unchanged_state
assert result.witness.gap_squared == Fraction(1, 16)
~~~

**Balance is an extra hypothesis.** Each fixed-output quadratic in this example has nonsingular polarization, so every nonzero hidden translation has zero sign correlation. The compiler checks only total mass. The caller must establish translation balance for the original presentation before passing `assume_balanced=True`.

| Operation | Output and scope |
|---|---|
| `test_record(law, rows, ...)` | Exact terminal total variation, a basis of all rows preserving the histogram, equality of the reduced states and a separating event if equality fails. |
| `invisible_basis(law, menu, ...)` | A basis spanning all invisible rows in the supplied linear menu when every active slice has the same polarization. Omitting the menu allows all hidden rows. The function rejects varying polarization. |
| `matrix_entry(law, rows, z, z_prime, ...)` | Exact entry of the recorded reduced state, even at an address having zero probability under the original law. An empty list gives the original entry. |
| `pair_loss(law, rows, z, z_prime, ...)` | One loss sample for two independent draws from the original law. Both addresses must have positive original probability. |

A single-address witness specifies a changed terminal probability. A two-address witness gives a twist with opposite relative signs at the two addresses. Choose any bit on which they differ. Use it to control a CNOT to every other differing bit, then apply H on that first bit. Either transformed address has the stated absolute probability gap. The code returns its exact square. The cost of estimating a very small gap by physical trials is a separate question.

For a pair of addresses $z,z'$ the recorded matrix element is a quadratic sum over two histories subject to the affine equation $Lk=Lk'$. Let $\rho_0=|\psi\rangle\langle\psi|$ and $\rho_L$ denote the two states. Two independent tickets from $p(z)=\rho_0(z,z)$ give the identity

$$
\mathbb E\left[1-\frac{\rho_L(z,z')}{\rho_0(z,z')}\right]
=1-\langle\psi|\rho_L|\psi\rangle .
$$

Indeed $p(z)p(z')=\rho_0(z,z')^2$ for these real amplitudes. The ratio is an average over the linear twists. At an active address a twist either preserves the amplitude up to sign or sets it to zero. The surviving twists form a linear space. On their intersection the relative sign is quadratic with zero constant term. A proper intersection has relative size at most $1/2$. If the intersection is the entire space, a nonzero quadratic has absolute bias at most $1/2$. Hence the loss is zero or lies in $[1/2,3/2]$, even if the terminal probabilities change.

## What the checks compare

- [Reduction](check_reduction.py) groups the exact retained and discarded amplitudes by joint label. It checks 1,537 combinations of quadratics, reduction directions and record spaces.
- [Fibers](check_fibers.py) enumerates 2,048 phases up to output signs with two hidden bits and two outputs. Of these, 280 satisfy balance. Each is tested against five row spaces.
- [Compiler](check_compiler.py) compares the exact code with direct density matrices, including 1,020 separating events, 22,400 entries and 1,400 pair-loss means. A 96-hidden-bit example uses one slice and 48 output bits.
- [Graph construction](check_graph.py) simulates the version with one edge per selector address on all labelled graphs through three vertices. It separately checks the constant-gap selector on all 502 nonzero edge words through eight edges. The latter check enumerates the parity masks, without building the larger circuit.
- [Feedback](check_feedback.py) extends the [continuation benchmark](../../benchmarks/continuations/README.md) by recording $Lk+vc$. It checks 367 choices with both phases, nine cases of equality in a classical memory bound and 60 seeded stochastic models, using rational arithmetic.
- [Calibration](check_rates.py) verifies the integer recurrence for the discrete mixer test through 24 Hadamards. The power-law rate examples use floating point.

These are model calculations. The finite tests check implementations and examples. The general proofs and the assumptions about what a device records require separate review.
