# Reconstructing quantum circuit expectations from values and derivatives

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

Two four-qubit circuits agree at every angle accessible to the evaluator without non-Clifford expansions. Their slopes distinguish the two target signs. We ask when a simulator can recover one expectation from such values and derivatives. [Theorem 2.2](main.pdf) charges for every attempted grid point, including failures. A complete grid of derivatives can reduce the number of sample locations. Any $2D+1$ distinct successful values on the grid also suffice at degree $D$ if the evaluator can supply enough precision.

The [source](main.tex) proves both bounds. The [attribution and proof guide](REVIEW.md) separates the established interpolation and rotation identities from the combined work and error guarantee.

## Input and guarantees

The input is an explicit Clifford/Pauli-rotation word, computational-basis input with optional Clifford preparation, and a selected Hermitian Pauli observable. Every angle has the form `pi * alpha_pi + frequency * theta`, where `alpha_pi` is rational and `frequency` is an integer. Pauli-axis signs are absorbed into both parameters before folding. Qubit zero is the low bit of an address.

The calculation folds commuting blocks relative to a chosen Clifford target, tracks global phases and bounds the Fourier degree from the circuit. At each node the evaluator attempts all requested derivatives. If one branch exceeds its cap, the whole node is erased and its work still counts. Rational weights certify the final error from the available data.

For `m` rotations, derivative order `r`, per-branch cap `K`, and `M` attempted nodes, evaluation costs

$$
M\cdot 2^{K+1}\binom{2m+r}{r}\mathrm{poly}(N,m,r,K,P,L).
$$

Here $P=\lceil\log_2(1/\eta)\rceil$ for requested absolute error $\eta$ at each node. The parameter $L$ is the sum of the bit lengths of the largest absolute frequency, the degree bound $D$ and the grid size $M$.

For degree `D > 0`, put `d = 2D+1`, `kappa = 1/(sqrt(r+1)*(r+1)^r)` and let `b` count erased nodes. The sufficient conditions for stable recovery are

$$
M(r+1)\ge d,\qquad b(r+1)d/M\le\kappa^2/2.
$$

The error is at most `sqrt(2*d*(r+1))*eta/kappa + zeta`. At degree zero, one certified value suffices.

For $b\ge1$ the sufficient condition implies $M\ge2bd$. The surviving values alone then meet the stable value-only test. The point-count saving from derivatives applies to a complete grid. The integer slopes also force period $\pi$ in this rotation convention. Section 2 explains how to use the reduced frequency set by changing the sampled angles. The default routine uses the full grid. The [period comparison](../../tests/examples/check_m3.py) keeps $K=0$ and reduces the four-qubit example from 80 amplitude evaluations to 40 on a complete reduced grid or 25 with five selected pairs and an explicit residual check.

For positive degree, Theorem 5.5 uses any `d` distinct successful grid values and constructs Lagrange weights bounded by `M^(d-1)`. The error bound becomes `d*M^(d-1)*eta + zeta`. Accuracy `epsilon` then needs `O(D log M + log(D/epsilon))` bits. This helps when the evaluator can increase its precision at polynomial cost in the number of bits. With fixed noisy data the amplification may make the bound useless. All attempts and higher-precision reruns count.

Section 5 gives the finite-precision proofs. Appendix A gives the Clifford arithmetic. Appendix B optimizes a rational relaxation by linear programming. Appendix C gives the rounding bound for Lagrange weights, then describes the implemented arithmetic and tests. The runtime checks an L1 residual on the stable grid. It can also try one solve on surviving rows after the coverage test fails. The explicit Lagrange construction and Parseval L2 refinement are proved only.

## Run

Run from the repository root.

```bash
python3 -m unittest discover -s tests/clifford_reconstruction -v
python3 code/clifford_reconstruction/demo.py --pairs 8 --order 1
python3 code/clifford_reconstruction/demo.py --pairs 8 --perturb 1 --order 1
python3 benchmarks/clifford_reconstruction/run_benchmark.py
python3 papers/build.py clifford_reconstruction
```

The runtime and benchmark require Python 3.10 or later and use only its standard library. The independent small dense oracle requires `mpmath`. Tests use `unittest`. To compile with pdfLaTeX directly, run the following from the repository root.

```bash
mkdir -p build/clifford_reconstruction
pdflatex -output-directory=build/clifford_reconstruction papers/clifford_reconstruction/main.tex
```

Run LaTeX sufficiently often to resolve internal references. The repository build helper writes the result to `build/standalone/clifford_reconstruction/main.pdf`.

## Python interface

Add the repository's `code` directory to the module search path. Avoid importing a package named `code`, which would conflict with Python's standard library.

```python
from fractions import Fraction
import sys
sys.path.insert(0, "code")
from clifford_reconstruction import cosine_family, reconstruct_circuit

circuit = cosine_family(16)       # 33 qubits, 145 rotations
result, jets = reconstruct_circuit(
    circuit,
    order=1,
    cap=1,
    eta=Fraction(1, 2**30),
    zeta=Fraction(1, 2**30),
)
assert result.status == "ok"
assert result.sign == 1
print(result.interval.lo, result.interval.hi)  # exact rational endpoints
```

`Word.gates` is a chronological sequence. Thus the listed gates `G1, G2` represent `G2 @ G1`. The Python operator `a @ b` denotes the ordinary operator product `a*b`. `Word.phase8` is the exponent of `exp(i*pi/4)`, retained modulo eight. A Hermitian Pauli is `(-1)^sign * i^popcount(x&z) * X^x * Z^z`.

`evaluate_jet` returns intervals for `E^(q)(theta_star) / degree**q`. The derivative is with respect to the angle **in radians**, even though its argument `anchor_pi` specifies `theta_star/pi`. In that low-level API `degree` is a positive normalization scale. The high-level `reconstruct_circuit` obtains and uses a genuine global degree certificate directly from circuit syntax.

For a separately supplied anchor, the standalone jet theorem additionally charges the full numerator/denominator bit length of `anchor_pi`. On the half-shifted grid that length is `O(log M)`.

`reconstruct` and `verify_weights` are lower-level interfaces for **already certified** interval data and a valid Fourier-degree/norm bound. They check anchor, derivative order, and normalization metadata. Supplied intervals are mathematical hypotheses at this interface. Rerunning the node evaluator supplies those hypotheses from circuit syntax.

## When coverage fails

The default call returns an erasure if the stable-grid condition fails. With `residual_bits=192` the same call tries one solve on the retained rows when there are at least `d` of them and `max_bits` permits it. Failed attempts count. The success certificate has `regime="verified_residual"` in this case. `zeta` covers only the Fourier residual. Read the returned interval and the actual `data_error_multiplier` before using the result. The interval can still include zero. Neither this option nor the default mode claims success for arbitrary supplied precision and term limits.

## What is certified

The runtime uses rational interval endpoints with outward dyadic rounding. It encloses pi using Machin's formula and alternating rational arctangent series, and encloses sine/cosine using bounded-interval Taylor remainders. Clifford amplitudes are evaluated exactly as a power of square root of two times an eighth root of unity, or zero, by binary affine elimination and modulo-four quadratic Gauss elimination. No dense state vector is used.

The reconstruction weights are Gaussian rationals. An exact rational linear solve proposes them. We independently verify their action on every Fourier mode with an interval residual. Each certificate records the following data.

- row identifiers `(node_index, derivative_order)`
- real and imaginary rational parts of each weight
- the Fourier residual bound
- the actual coefficient multiplying input-interval error
- arithmetic precision and bandwidth-certificate fields.

`verify_weights` recomputes the interval from these weights and the certified node data without trusting the original linear solve. The actual final interval is a rational weighted sum of the data, enlarged by a proved Fourier residual. It is intersected with `[-1,1]`.

`result.sign` is `+1` only if the interval lies strictly above zero, `-1` only if it lies strictly below zero, and `None` when it remains unresolved. An unresolved interval is still a valid certified output. If a required check fails within the stated budgets, the call returns `status="erasure"`. The result contains no substituted point estimate.

## Implementation scope

| Mathematical component | Runtime status |
|---|---|
| Exact signed-Pauli/Clifford primitives, including global phase | Implemented |
| Relative block folding and single-rotation fallback | Implemented |
| Syntax-derived effective degree | Implemented |
| Capped normalized jets for rational-multiple-of-pi affine angles | Implemented with outward intervals |
| Value and Hermite reconstruction with entire-node erasures | Implemented |
| Rational-weight L1 residual verification | Implemented and independently rechecked in tests |
| Single solve outside the sufficient coverage bound | Opt in with `residual_bits`. Accepted by actual residual and weighted input intervals. |
| Lagrange construction for arbitrary surviving values | Proved with a precision construction. Unimplemented. |
| Parseval L2 residual refinement | Proved. The runtime uses its valid L1 bound. |
| Optimal interval linear program in the manuscript | Proved. Optimizer unimplemented. |
| External gate-set synthesis or optimized frequency selection | External preprocessing |

The implementation retains the current branch list. This gives the same work regime with space proportional to the enumerated list times polynomial word storage. Optional precision and term caps can erase a theoretically evaluable node. All such erasures are counted by the grid procedure.

## Verification and benchmark record

The 19 tests compare Gauss sums with enumeration, Clifford amplitudes with dense matrices and derivatives with high-precision calculations. They cover expansion and precision caps, missing nodes, degree zero, integer endpoints, a physical response with exact target zero and serialized certificates with large rational weights. `RI` converts integer endpoints to fractions and rejects Python floats. Use `decode_rational` from `clifford_reconstruction` for certificate entries. It accepts ordinary fractions and `qhex1:NUM/DEN` for signed base-16 numerator and positive base-16 denominator when either exceeds 2048 bits.

Call `decode_metadata(json.loads(json.dumps(result.as_dict())))` before reading large integer fields. The metadata codec uses `ihex1:` followed by signed hexadecimal digits above 2048 bits, independently of rational strings. Tests cover a raw degree of $2^{15001}$ and an effective degree of zero. The strict `max_terms` limit includes the initial term and all retries per node. `max_live_terms` counts pending terms, including partial lists at cutoff.

The benchmark writes JSON and CSV under `build/benchmarks/clifford_reconstruction/`. Use `--output PATH.json` for a custom destination or `--refresh` to replace the tracked [JSON](../../benchmarks/clifford_reconstruction/results.json) and [CSV](../../benchmarks/clifford_reconstruction/results.csv). JSON includes the input tolerance, source hashes and platform information. The two direct controls evaluate the same folded word at zero and $\pi$ with the same expansion cap. Each requests the grid's achieved radius, or the original tolerance for a failed reconstruction. Counts include precision retries. Grid timings include reconstruction. Amplitude counts cover sample production.

| Word | Grid records | Direct control |
|---|---|---|
| Original, 3 to 65 qubits, zero or one perturbed pair | 16 certified positive intervals. At 65 qubits, first derivatives use 304 terms and 10 amplitudes without perturbation, 352 terms and 40 amplitudes with one perturbation. | All 16 succeed with fewer amplitudes. The odd grids already include $\pi$. |
| Shifted phase $\varphi=\pi/16$, 65 qubits | Both orders recover a positive sign at $K=0$. | Erased at $K=0$. Two amplitudes suffice at $K=1$. |
| Four-qubit GHZ pair | All 16 nodes succeed in each of four runs. Values alone are ambiguous. First derivatives recover both target signs at $K=0$. | Both words erase at $K=0$. At $K=4$ each takes 16 amplitudes, versus 80 for the full grid with derivatives. |

The JSON field `simulated_erasures` records three additional tests. All 16 nodes were generated and charged at `K=0`. The default rule declined each withheld subset. A single 192-bit solve on the same retained rows certified both GHZ signs from nine value–slope pairs and the three-qubit shifted cosine from five consecutive values. The input multipliers were 3.09 and 239.07 respectively. These are deliberate omissions, separate from natural cap failures.

Try the two signs on the same accessible grid.

```python
from clifford_reconstruction import aliased_ghz, reconstruct_circuit

for sign in (1, -1):
    circuit = aliased_ghz(sign)
    values, _ = reconstruct_circuit(circuit, nodes=16, cap=0, order=0)
    jets, _ = reconstruct_circuit(circuit, nodes=16, cap=0, order=1)
    assert values.status == "erasure" and values.erasures == 0
    assert jets.sign == sign
```

Section 6 proves that the two GHZ words agree at every angle accessible to this fold at cap zero, yet have opposite slopes and opposite target signs. The ambiguity concerns the value data. The circuit descriptions admit elementary symbolic evaluation. This example establishes no runtime separation.
