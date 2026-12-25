# Relative Clifford contractions and certified reconstruction of circuit expectations

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

**Where the contribution lies.** I would present Theorem 2.2 as a synthesis. Rotation folding, Taylor expansion about Clifford points and interpolation from distinct samples all have close precedents. The question here is whether a supplied circuit can produce enough certified data for a given error budget once failed evaluations and precision count. A useful comparison has to include both sample production and reconstruction.

## Exact main theorem and input

The input is an explicit Clifford/Pauli-rotation word with angles `α_l+ν_l θ`, rational `α_l/π`, integer `ν_l`, a computational-basis input with supplied Clifford preparation, and a selected Hermitian Pauli observable. Pauli-axis signs are absorbed into both angle parameters. The target is `E(θ)=⟨x|U(θ)†ZU(θ)|x⟩`, with a certified Fourier degree `D`.

Theorem 2.2 uses the half-shifted grid `θ_j=2π(j+1/2)/M`. At each successful node it certifies `E^(q)(θ_j)/D^q` for `0≤q≤r` and `D>0` to absolute error `η`. The target is `E(0)` and `ζ` covers reconstruction error. For `m` rotations, per-branch defect cap `K`, and `M` attempted nodes, evaluation work is

$$
M2^{K+1}\binom{2m+r}{r}\operatorname{poly}(N,m,r,K,\text{precision},\log(2+\max|\nu_l|),\log(2+D),\log(2+M)).
$$

Every attempted branch and every erased node is charged. Let `d=2D+1`, `κ_r=1/[√(r+1)(r+1)^r]`, and let `b` be the actual number of erased nodes. If

$$
M(r+1)\ge d,\qquad b(r+1)d/M\le\kappa_r^2/2,
$$

the error is at most `√(2d(r+1))*η/κ_r + ζ`. Reconstruction has polynomial bit cost for fixed `r` in the explicit dimensions, data bit lengths, and requested precision. Degree magnitude, anchor bit length, derivative order, conditioning, and all failed searches remain separate charged resources.

For `D>0` and `r=0`, Theorem 5.5 uses any `d` distinct structurally successful grid nodes. Its weights have modulus at most `M^(d-1)` and its error bound is `d*M^(d-1)*eta + zeta`. The required accuracy uses `O(D log M + log(D/epsilon))` bits. A node may still fail if its numerical or term cap is too low. The bit bound helps only when the evaluator can supply the increased precision at acceptable cost. For `D=0` one certified value suffices.

## Proof and implementation

| Component | Where to check it |
|---|---|
| Relative commuting-block fold | Theorem 3.1 tracks signed axes and phases. Implemented. |
| Capped normalized derivatives | Theorem 4.1 counts branches, failed work and precision. Implemented. |
| Hermite conditioning and bit work | Theorem 5.3 treats aliasing and erasures. Corollary 5.4 specializes to values. Both are implemented. |
| Common residual certificate | Propositions 5.1–5.2 give the Parseval L2 bound. The runtime uses the valid L1 bound. |
| Arbitrary successful grid nodes | Theorem 5.5 and Corollary 5.6 give precision bounds. This construction is unimplemented. |
| Interval optimization | Appendix B proves optimality within a rational relaxation. The optimizer is unimplemented. |

## Closest primary comparisons

| Primary result | Established input/output | Difference to assess |
|---|---|---|
| [Dehaene and De Moor, Clifford quadratic representations](https://arxiv.org/abs/quant-ph/0304125) and [Aaronson and Gottesman, stabilizer simulation](https://arxiv.org/abs/quant-ph/0406196) | Efficient exact Clifford/stabilizer primitives | The fold must track global Clifford-word phases because they contribute to the summed expectation. |
| [Amy and Gheorghiu, rotation folding](https://arxiv.org/pdf/1912.06070#page=8) | Clifford conjugation and merging of rotations | Theorem 3.1 keeps a chosen Clifford target, its global phase and explicit residual terms. Compare after ordinary merging. |
| [Begušić, Hejazi and Chan](https://doi.org/10.1063/5.0269149) | Truncated Heisenberg Pauli expansions for expectation values | The evaluator returns the complete requested derivative list within the error budget or erases the entire node. |
| [Meyer et al., p. 3](https://arxiv.org/pdf/2507.06344#page=3) | Taylor coefficients at Clifford points for local approximation | Theorem 4.1 also allows capped non-Clifford residuals. Section 5 uses the derivatives for reconstruction across nodes. |
| [Wierichs et al., §3.1](https://arxiv.org/pdf/2107.12390#page=5) | A degree-`D` response is determined by any `2D+1` distinct values in one period | Theorem 5.5 charges precision for an arbitrary successful subset of a finite grid. Exact identifiability is already known. |
| [Simon et al.](https://doi.org/10.1137/23M1609543) | Trigonometric interpolation from black-box circuit evaluations | Theorem 2.2 includes the supplied circuit and the cost of every attempted evaluation. |
| [Berrut and Welscher](https://doi.org/10.1016/j.acha.2007.01.004) | Trigonometric Hermite interpolation with equidistant values and slopes | Theorem 5.3 allows higher derivatives and missing whole nodes under a sufficient conditioning bound. |

## Strongest example

Example 6.1 has an unbounded displayed non-Clifford gate count but effective degree two and relative defect at most one. Perturbing `t` paired angles gives defect at most `2t+1` while retaining degree two. The existing benchmark includes 65 qubits and certified rational intervals without a dense state representation.

These examples also have elementary symbolic solutions. Their role is to test the relative-fold mechanism and its charged work, rather than establish a performance separation from an existing simulator. The raw-angle incidence proposition bounds only the declared raw-gate anchoring strategy; it does not bound every equivalent circuit or deformation.

## Reproduction

Run from the repository root.

```bash
python3 -m unittest discover -s tests/clifford_reconstruction -v
python3 code/clifford_reconstruction/demo.py --pairs 8 --order 1
python3 papers/build.py clifford_reconstruction
```

The twelve groups compare exact Clifford primitives and jets with independent finite or high-precision dense calculations, check erasures and degree zero, and reverify serialized rational certificates. The runtime uses the standard library; `mpmath` is confined to the independent dense oracle.

A useful benchmark would simplify the same circuit first, then compare against Pauli propagation or a stabilizer simulator for the same observable and target error. Include failed evaluations, retries and precision. The theorem takes the deformation and resource parameters as supplied. Finding enough affordable nodes for a general circuit remains open.

## Proof questions

1. Are distinct grid denominators bounded below before inversion, with all products, rational bit lengths, and weight-construction precision charged?
2. Does the success premise concern structural defect caps, while numerical and term caps may still erase nodes?
3. Does the common certificate use global boundedness of the deformation and the correct transformed real derivatives?
4. Are stable fixed-noise reconstruction and arbitrary-node bit-precision reconstruction kept distinct?
