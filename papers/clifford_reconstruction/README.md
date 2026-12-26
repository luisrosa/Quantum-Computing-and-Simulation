# Relative Clifford contractions and certified reconstruction of circuit expectations

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

We recover one expectation at a target angle from the values and derivatives we can compute elsewhere. [Theorem 2.2](main.pdf) charges for every attempted grid point, including failures. A complete grid of derivatives can reduce the number of sample locations. Any $2D+1$ distinct successful values on the grid also suffice at degree $D$ if the evaluator can supply enough precision.

The [source](main.tex) proves both bounds. The [attribution and proof guide](REVIEW.md) separates the established interpolation and rotation identities from the combined work and error guarantee.

## Input and guarantees

The input is an explicit Clifford/Pauli-rotation word, computational-basis input with optional Clifford preparation, and a selected Hermitian Pauli observable. Every angle has the form `pi * alpha_pi + frequency * theta`, where `alpha_pi` is rational and `frequency` is an integer. Pauli-axis signs are absorbed into both parameters before folding. Qubit zero is the low bit of an address.

The calculation folds commuting blocks relative to a chosen Clifford target, tracks global phases and bounds the Fourier degree from the circuit. At each node the evaluator attempts all requested derivatives. If one branch exceeds its cap, the whole node is erased and its work still counts. Rational weights certify the final error from the available data.

For `m` rotations, derivative order `r`, per-branch cap `K`, and `M` attempted nodes, evaluation costs

$$
M\,2^{K+1}\binom{2m+r}{r}\operatorname{poly}(N,m,r,K,\text{precision},\log(2+\max|\nu|),\log(2+D),\log(2+M)).
$$

For degree `D > 0`, put `d = 2D+1`, `kappa = 1/(sqrt(r+1)*(r+1)^r)` and let `b` count erased nodes. The sufficient conditions for stable recovery are

$$
M(r+1)\ge d,\qquad b(r+1)d/M\le\kappa^2/2.
$$

The error is at most `sqrt(2*d*(r+1))*eta/kappa + zeta`. At degree zero, one certified value suffices.

For $b\ge1$ the sufficient condition implies $M\ge2bd$. The surviving values alone then meet the stable value-only test. The point-count saving from derivatives applies to a complete grid. The integer slopes also force period $\pi$ in this rotation convention. Section 2 explains how to use the reduced frequency set by changing the sampled angles. The code uses the original full grid.

For positive degree, Theorem 5.5 uses any `d` distinct successful grid values and constructs Lagrange weights bounded by `M^(d-1)`. The error bound becomes `d*M^(d-1)*eta + zeta`. Accuracy `epsilon` then needs `O(D log M + log(D/epsilon))` bits. This helps when the evaluator can increase its precision at polynomial cost in the number of bits. With fixed noisy data the amplification may make the bound useless. All attempts and higher-precision reruns count.

Section 5 gives the finite-precision proofs. Appendices A–B give the Clifford arithmetic and an optional interval linear program. The runtime implements stable grid reconstruction and an L1 residual check. Arbitrary-node reconstruction and the Parseval L2 refinement are proved only.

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

## What is certified

The runtime uses rational interval endpoints with outward dyadic rounding. It encloses pi using Machin's formula and alternating rational arctangent series, and encloses sine/cosine using bounded-interval Taylor remainders. Clifford amplitudes are evaluated exactly as a power of square root of two times an eighth root of unity, or zero, by binary affine elimination and modulo-four quadratic Gauss elimination. No dense state vector is used.

The reconstruction weights are Gaussian rationals. An exact rational linear solve proposes them. We independently verify their action on every Fourier mode with an interval residual. Each certificate records the following data.

- row identifiers `(node_index, derivative_order)`
- real and imaginary rational parts of each weight
- the Fourier residual bound
- the actual coefficient multiplying input-interval error
- arithmetic precision and bandwidth-certificate fields.

`verify_weights` recomputes the interval from these weights and the certified node data without trusting the original linear solve. The actual final interval is a rational weighted sum of the data, enlarged by a proved Fourier residual. It is intersected with `[-1,1]`.

`result.sign` is `+1` only if the interval lies strictly above zero, `-1` only if it lies strictly below zero, and `None` when it remains unresolved. An unresolved interval is still a valid certified output. A failed defect cap, node-work cap, precision cap, or sufficient coverage test produces `status="erasure"`. The result contains no substituted point estimate.

## Implementation scope

| Mathematical component | Runtime status |
|---|---|
| Exact signed-Pauli/Clifford primitives, including global phase | Implemented |
| Relative block folding and single-rotation fallback | Implemented |
| Syntax-derived effective degree | Implemented |
| Capped normalized jets for rational-multiple-of-pi affine angles | Implemented with outward intervals |
| Value and Hermite reconstruction with entire-node erasures | Implemented |
| Rational-weight L1 residual verification | Implemented and independently rechecked in tests |
| Arbitrary-successful-node interpolation | Proved with a precision construction. Unimplemented. |
| Parseval L2 residual refinement | Proved. The runtime uses its valid L1 bound. |
| Optimal interval linear program in the manuscript | Proved. Optimizer unimplemented. |
| External gate-set synthesis or optimized frequency selection | External preprocessing |

The implementation retains the current branch list. This gives the same work regime with space proportional to the enumerated list times polynomial word storage. Optional precision and term caps can erase a theoretically evaluable node. All such erasures are counted by the grid procedure.

## Verification and benchmark record

The twelve test groups compare Gauss sums with enumeration, Clifford amplitudes with dense matrices and derivatives with high-precision calculations. They also check global phases, defect and precision caps, missing nodes, degree zero, interval handling and serialized certificates.

`benchmarks/clifford_reconstruction/results.json` and `.csv` record 16 executions with 3, 9, 33, and 65 qubits, with and without one perturbed pair, at derivative orders zero and one. All 16 returned certified positive intervals. Effective degree remained two while raw degree increased from 6 to 130. At 65 qubits the unperturbed first-order case used three nodes, 406 created terms and ten exact amplitude evaluations. The perturbed case used 472 created terms and forty amplitude evaluations. These counts measure work on the displayed family. A direct symbolic calculation also evaluates it.

The tests establish agreement on the recorded cases. A performance comparison must include direct evaluation of the same simplified circuit at the same certified accuracy.
