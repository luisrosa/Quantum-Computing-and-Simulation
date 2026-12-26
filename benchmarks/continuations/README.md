# One prefix, several possible experiments

[Run data](results.json) · [Code](run.py) · [M4](../../papers/quadratic_compatibility/README.md) · [M5](../../papers/gaussian_tensor_trains/README.md)

Run `python3 benchmarks/continuations/run.py` from the repository root. Results go to `build/benchmarks/continuations/`. Use `--check` for exact transcript comparisons only, or `--refresh` to replace the reference run. No external package is required.

## Which information survives?

On $2m+1$ zero wires, apply Hadamards everywhere, then $CCZ(x_0,x_i,y_i)$ for $1\le i\le m$, then a Hadamard on each $y_i$. The uniform output has $y_i=x_0x_i$. Optionally apply $Z(x_0)$ at the end of the prefix. The two preparations have identical probabilities at every address. For example the parity of $y_1$ has expectation $1/2$. Conditional on the measurement $x_1=a$ its expectation is $1-a$. The compiled law answers both.

Now measure $x_1$. If it is zero apply $H(x_0)$, otherwise apply $Z(x_0)$. Report all wires, including the first record. The phase choice becomes visible exactly on the event that all $m$ tail bits are zero. Only then do the two control values have the same remaining output, so they interfere. The two transcript laws have total variation distance $2^{-m}$.

For $m=1,2,3$, the code constructs the actual signed state from the gates, branches and continues it exactly. Independently, it enumerates all fair tapes in the ticket emulator, including the unused last bit on one branch. It checks both joint laws and every static probability against the compiled law. A deterministic choice of next instruction given only the static probabilities could never distinguish these preparations. The returned compiler object also stores the source phase for provenance. Reading that phase again would be an additional operation beyond the probability interface.

## How much memory does this example require?

Fix the width and these two preparations. A single bit $s$ identifying the phase choice suffices to distinguish them and is necessary for exact prediction. This counts the information retained about the preparation. It excludes the common circuit description, the sampled output and the working space used to produce it.

The [direct sampler](run.py) draws a uniform tail $u$ of $m$ bits and a fair control $c$. It reports $a=u_1$, keeps $u$ and outputs $y=cu$. When $a=1$, the last gate is diagonal, so the final control is $c$. When $a=0$ and $u\ne0$, the two values of $c$ have different $y$, so the Hadamard gives a fresh fair control. When $u=0$ the amplitudes interfere and the control is $s$.

For $m\ge2$ choose a nonzero tail with $a=0$. Each of its four records has probability $2^{-(m+2)}$. A fair-bit decision tree with maximum depth $b$ can be padded to exactly $b$ flips, so this probability forces $b\ge m+2$. The sampler attains that bound. At $m=1$ there is no such tail, and two bits suffice and are necessary because a record has mass $1/4$. These are worst-case budgets conditional on the preparation. The test compares the direct sampler with both other implementations on every record at the three indicated sizes.

## Can another ending recover the phase?

Yes. Undo the map $y\mapsto y+cu$ before applying the Hadamard to the control. That gives the phase bit on every tail. When a private register records $Lk+vc$ on the hidden string $k$, the same ending still recovers the phase from a parity of the visible bits if $v$ belongs to the image of $L$. Otherwise the accessible density matrices coincide. The [proof and classical memory bound](../../research/hidden_records/records.pdf) accompany an [exact check of 367 choices](../../research/hidden_records/check_feedback.py).

## Let the next instruction vary

Run `python3 benchmarks/continuations/interfaces.py` for the [matched data](interfaces.json). The [runner](interfaces.py) handles both phase choices for $m=1,2,3,4$. It takes one terminal parity, then 12 affine events conditioned on individual tail bits, then a separate continuation applying $H(x_0)$ and reading the parity of $x_0$. Each conditional query computes both the joint and the marginal mass. Every comparison is exact. The two phases give the same answers through the first 13 requests.

| Nine wires, phase zero | Setup (µs) | Setup peak (bytes) | Terminal parity (µs) | 12 conditional queries (µs) | Coherent continuation (µs) |
|---|---:|---:|---:|---:|---:|
| Dense integers | 374 | 12,576 | 91 | 2,148 | 39 |
| Compiled probabilities | 369 | 13,568 | 33 | 781 | Unsupported |
| Signed Gaussian expansion | 1,531 | 32,336 | 4,567 | 114,386 | 4,941 |

The two amplitude methods update from gates. The probability compiler receives the explicit history polynomial for this family. The setup costs exclude construction of those inputs. These are medians of three local runs. At seven wires the dense method still wins on the conditional batch. At nine wires the signed expansion retains 16 terms, and its event sums expand pairs of terms. Preparing these descriptions need not be equally easy on other circuits.

After the extra Hadamard the expectation is $(-1)^s 2^{-m}$ with phase bit $s$. Only all-zero tails allow interference. All other pairs have distinct $y$ strings and contribute zero to the expectation. The two amplitude methods agree on both signs. The probabilities alone cannot support this request. This test uses a deterministic parity calculation, so it draws no random bits. The minimum randomness for sampling the original law is $m+1$ fair bits. The separate ticket test above charges the full tape for the adaptive run.

As with the first runner, `--check` runs small exact comparisons and `--refresh` explicitly replaces the recorded results.

## How much reuse pays for compilation?

Each input is the explicit graph ANF. Compare 48 seeded affine events against summing over $x$ after substituting $y$, a family-specific elimination that is told to split on $x_0$, and a generic compiler that must find the shared factor. All three give identical rational answers. No timing determines a mathematical result.

| $m$ | Setup (ms) | Enumerate $x$ (µs/query) | Known split (µs/query) | Compiled (µs/query) | First cheaper query count vs enumeration |
|---|---:|---:|---:|---:|---:|
| 4 | 0.376 | 11.1 | 6.1 | 36.1 | None |
| 8 | 1.086 | 169.8 | 8.7 | 53.5 | 10 |
| 12 | 2.534 | 2794.8 | 10.7 | 69.4 | 1 |

These are medians of three runs on one installation. A separate run measures peak Python allocations with `tracemalloc`. The first strictly cheaper integer query count is $\lfloor S/(q_d-q_c)\rfloor+1$ for positive savings and is undefined otherwise. Knowing the split wins at every measured width. The generic method discovers it and pays for a reusable interface. A single feasibility call with allowed defect $m$ can choose the zero core, exhausting the four-branch budget. Incremental discovery uses just two branches and $m+1$ fair bits.

## A static conversion and a failure

M5 Example 5.6 at $m=8$ returns bond one on all 15 cuts. We verify the squared error $255/65536$ using the complete diagonal support and the returned train's full mass. The certificate is $3331/65536$. Of 3,014 Gaussian calls, 2,160 occur in the four-copy statistic. The list counter peaks at six terms.

A second comparison uses identical bond cap one and relative squared tolerance $1/8$ on the example and on the flat diagonal without the spike. The former passes, the latter stops at the first cut with residual $1/512$ above the target $1/2048$. A failed trial certifies the residual on the selected columns only. The timing of a stopped run measures work until failure.

| Relative tolerance $1/8$, bond cap one | Time (ms) | Peak traced bytes | Peak terms | Gaussian calls | Of which four-copy |
|---|---:|---:|---:|---:|---:|
| Spike and diagonal, certified | 171.77 | 280,288 | 6 | 3,014 | 2,160 |
| Flat diagonal, stopped at cut one | 2.05 | 30,928 | 2 | 40 | 16 |

These timings exclude the independent check of the output error. The test for unintended enumeration disables the dense entry helper on a matrix with $2^{40}$ addresses.
