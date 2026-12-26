# Reconstructing quantum circuit expectations from values and derivatives

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

**Theorem 2.2 combines sample production and verification.** We count the cost of producing every attempted value and derivative, including failures. We certify the final error on the actual surviving data. We credit rotation folding, Taylor expansion at Clifford points, trigonometric interpolation and inverse Vandermonde bounds to their established sources.

## Exact main theorem and input

The input is an explicit Clifford/Pauli-rotation word with angles `α_l+ν_l θ`, rational `α_l/π`, integer `ν_l`, a computational-basis input with supplied Clifford preparation, and a selected Hermitian Pauli observable. Pauli-axis signs are absorbed into both angle parameters. The target is `E(θ)=⟨x|U(θ)†ZU(θ)|x⟩`, with a certified Fourier degree `D`.

Theorem 2.2 uses the half-shifted grid `θ_j=2π(j+1/2)/M`. At each successful node it certifies `E^(q)(θ_j)/D^q` for `0≤q≤r` and `D>0` to absolute error `η`. The target is `E(0)` and `ζ` covers reconstruction error. For `m` rotations, per-branch expansion cap `K`, and `M` attempted nodes, evaluation work is

$$
M\cdot 2^{K+1}\binom{2m+r}{r}\mathrm{poly}(N,m,r,K,P,L).
$$

Here $P=\lceil\log_2(1/\eta)\rceil$ for requested absolute error $\eta$ at each node. The parameter $L$ is the sum of the bit lengths of the largest absolute frequency, the degree bound $D$ and the grid size $M$.

Every attempted branch and every erased node is charged. Let `d=2D+1`, `κ_r=1/[√(r+1)(r+1)^r]`, and let `b` be the actual number of erased nodes. If

$$
M(r+1)\ge d,\qquad b(r+1)d/M\le\kappa_r^2/2,
$$

the error is at most `√(2d(r+1))*η/κ_r + ζ`. Reconstruction has polynomial bit cost for fixed `r` in the explicit dimensions, data bit lengths, and requested precision. Degree magnitude, sample point bit length, derivative order, conditioning, and all failed searches remain separate charged resources.

For `D>0` and `r=0`, Theorem 5.5 uses any `d` distinct structurally successful grid nodes. Its weights have modulus at most `M^(d-1)` and its error bound is `d*M^(d-1)*eta + zeta`. The required accuracy uses `O(D log M + log(D/epsilon))` bits. A node may still fail if its numerical or term cap is too low. The bit bound helps only when the evaluator can supply the increased precision at acceptable cost. For `D=0` one certified value suffices.

## Proof and implementation

| Component | Where to check it |
|---|---|
| Combining commuting rotations after Clifford conjugation | Theorem 3.1 tracks signed axes and phases. Implemented. |
| Capped normalized derivatives | Theorem 4.1 counts branches, failed work and precision. Implemented. |
| Hermite conditioning and bit work | Theorem 5.3 treats aliasing and erasures. Corollary 5.4 specializes to values. Both are implemented. |
| Common residual certificate | Propositions 5.1–5.2 give the Parseval L2 bound. The runtime uses the valid L1 bound. |
| Single solve after failed coverage | Section 5 applies Proposition 5.2 to the retained rows at a specified precision. Implemented and tested, with no uniform multiplier guarantee. |
| Arbitrary successful grid nodes | Theorem 5.5 and Corollary 5.6 give precision bounds. This construction is unimplemented. |
| Interval optimization | Appendix B proves optimality within a rational relaxation. The optimizer is unimplemented. |

## Closest primary comparisons

| Primary result | Established input/output | Attribution in this paper |
|---|---|---|
| [Dehaene and De Moor, Clifford quadratic representations](https://arxiv.org/abs/quant-ph/0304125) and [Aaronson and Gottesman, stabilizer simulation](https://arxiv.org/abs/quant-ph/0406196) | Efficient exact Clifford/stabilizer primitives | The fold must track global Clifford-word phases because they contribute to the summed expectation. |
| [Amy and Gheorghiu, rotation folding](https://arxiv.org/pdf/1912.06070#page=8) | Clifford conjugation and merging of rotations | Theorem 3.1 specializes this operation to a chosen Clifford term of a propagated observable, keeping the phase and residual angles. |
| [Begušić, Hejazi and Chan](https://doi.org/10.1063/5.0269149) | Truncated Heisenberg Pauli expansions for expectation values | The evaluator returns the complete requested derivative list within the error budget or erases the entire node. |
| [Meyer et al., p. 3](https://arxiv.org/pdf/2507.06344#page=3) | Taylor coefficients at Clifford points for local approximation | Theorem 4.1 also allows capped non-Clifford residuals. Section 5 uses the derivatives for reconstruction across nodes. |
| [Wierichs et al., §3.1](https://arxiv.org/pdf/2107.12390#page=5) | A degree-`D` response is determined by any `2D+1` distinct values in one period | Theorem 5.5 charges precision for an arbitrary successful subset of a finite grid. Exact identifiability is already known. |
| [Simon et al.](https://doi.org/10.1137/23M1609543) | Trigonometric interpolation from black-box circuit evaluations | Theorem 2.2 includes the supplied circuit and the cost of every attempted evaluation. |
| [Berrut and Welscher](https://doi.org/10.1016/j.acha.2007.01.004) | Trigonometric Hermite interpolation with equidistant values and slopes | We specialize the classical sampling argument to finite circuit data. |
| [Poghosyan](https://arar.sci.am/Content/46387/file_0.pdf), [Del Prete](https://arxiv.org/abs/0811.0149), [Brianzi and Del Prete](https://arxiv.org/abs/1009.2028) | Higher equal derivative orders on equidistant grids and missing-sample theory for band-limited functions on the line | We bound the effect of removing entire nodes on a finite periodic grid. |
| [Gautschi, Theorem 1](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=3) | Inverse Vandermonde row norm via separated nodes | The alias-class bound in Theorem 5.3 and chord estimate in Theorem 5.5 specialize this classical inequality. |

## Scope of the example

Example 6.1 has an unbounded displayed non-Clifford gate count but effective degree two and at most one non-Clifford expansion per branch. Perturbing `t` paired angles requires at most `2t+1` expansions while retaining degree two. The existing benchmark includes 65 qubits and certified rational intervals without a dense state representation.

These examples also have elementary symbolic solutions. They test the cost accounting for combining rotations after conjugation. The raw-angle incidence bound concerns individual rotations in the displayed circuit.

Two observations limit the sample-count claim.

- Integer slopes imply $E(\theta+\pi)=E(\theta)$. Rescaling to $E(\phi/2)$ permits three values for this degree-two response. The rescaled sample points can have different evaluation costs.
- If $b\ge1$, the Hermite condition implies $M\ge2bd$. Hence the surviving values alone meet the stable value-only test. The general derivative bound saves locations on complete grids.

## Fixed-cap controls

Section 6 includes two cases where evaluating at zero or its period translate $\pi$ fails at $K=0$. The shifted cosine is recoverable from values, while the four-qubit GHZ pair agrees at every accessible angle. Its derivatives separate the signs. This is ordinary aliasing realized by a particular circuit and fold. The input words identify their phases explicitly, and a larger cap solves either directly. In the original family the direct controls already beat grid reconstruction in amplitude counts. The [fixed-cap comparison](../../tests/examples/check_m3.py) evaluates eight pairs in one period and then five preselected pairs on that grid. The five-pair result relies on the residual calculation, since the uniform erasure condition fails. The recorded timings are local measurements.

## Controlled omissions

Section 7 also compares the default rule and one 192-bit solve after withholding successful samples. For the GHZ pair, retaining nine values with their slopes yields an interval of radius below $2.00\cdot 10^{-26}$ per sign. For the shifted three-qubit cosine, five consecutive values give a radius below $9.85\cdot 10^{-23}$ despite a multiplier exceeding 239. These are instance-specific interval checks. Both reconstruction rules see identical data. The benchmark charges all generated nodes and records attempts separately in `simulated_erasures` in the JSON file.

## Reproduction

Run from the repository root.

```bash
python3 -m unittest discover -s tests/clifford_reconstruction -v
python3 code/clifford_reconstruction/demo.py --pairs 8 --order 1
python3 benchmarks/clifford_reconstruction/run_benchmark.py
python3 papers/build.py clifford_reconstruction
```

The tests compare exact Clifford primitives and derivatives with independent dense calculations. They also check erasures, degree zero and serialized rational certificates. Only the independent dense oracle uses `mpmath`. The theorem takes the deformation and cap as inputs. It charges failed attempts and higher-precision retries whenever they occur.
