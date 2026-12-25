# Affine cancellation and normalized quotients of quantum histories

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

**What looks distinct.** The strongest candidate is Theorem 3.1. Pair cancellation explains why only fixed points survive. It takes a separate argument to show that the surviving signs agree on each image coset and that the resulting normalized history admits the same argument again. Theorem 5.1 gives a second, narrower claim about the limits of the rule in fixed coordinates. Neither claim settles the cost of obtaining equivalent reductions by other rewrites.

## Exact main theorem

The input is a fixed-degree Boolean ANF phase `f : F₂ᵗ → F₂` and an affine endpoint map `π(u)=x₀+Au`. Put `K=ker(A)`, `d=dim(K)` and `b=rank(A)`. Balance means `E_u (-1)^(f(u+h)+f(u)) = 1[h=0]` for every `h∈K`; it is stronger than normalization of the represented state.

For a supplied endpoint-preserving affine sign-reversing involution `τ(u)=u+Mu+β`, let `r=rank(M)` and `q=rank(M|K)`. Theorem 3.1 proves that the fixed set is nonempty, its phase is constant on `im(M)` cosets, and the quotient preserves **every normalized endpoint amplitude**, balance, and the phase-degree bound. Its dimensions are

$$
t'=t-2r,\qquad d'=d-r-q,\qquad b'=b-r+q.
$$

Verification and construction are polynomial for fixed degree. Complete rank-one discovery is proved for balanced cubics. The rank-three finder is complete for the stated separated six-variable cores only. General higher-rank discovery has a separate cost and is not supplied by the verifier.

## Exact sampling under the cubic hypothesis

Theorem 6.2 applies to a normalized cubic history with hidden dimension `d`. For an affine output event `C`,

$$
N_C=2^t p(C)=\sum_{h\in K}\sum_{u:\pi(u)\in C}(-1)^{f(u+h)+f(u)}.
$$

Each inner sum is a quadratic Gauss sum on an affine space. At most `2**d` calls compute a prefix numerator. One uniform `t`-bit ticket and `rank(A)` exact interval splits give exact sampling in **bounded** `2**d * poly(N)` work. The implementation additionally checks normalization; its total cap is `(rank(A)+1)*2**d` Gauss calls.

The executable functions are `endpoint_mass_numerator` and `sample_terminal_endpoint` in `code/affine_cancellation/cancellation.py` in this repository. The injected `draw_bits(t)` interface must return a uniform integer in `[0,2**t)` for the sampling guarantee. No random real oracle or probabilistic retry bound is hidden in the statement.

## Closest primary comparisons

| Primary result | Shared setting | What remains to compare |
|---|---|---|
| [Montanaro, Proposition 1](https://arxiv.org/pdf/1607.08473#page=3) | Circuit amplitudes as low-degree Boolean exponential sums | The representation is background. The question here is what happens to normalized amplitudes after the quotient. |
| [Amy, Eq. (1)](https://arxiv.org/pdf/2306.16369#page=1) | Balanced path sums have equal path magnitudes | Here balance imposes separate correlation equations for all nonzero shifts in `K`. Equal magnitudes alone do not imply them. |
| [Amy and Stinchcombe, Definition 10](https://arxiv.org/pdf/2408.02778#page=11) | The Hadamard-pair rewrite in a restricted symbolic system | In adapted coordinates the rank-one summation has this form. A comparison must charge the coordinate changes and track intermediate sizes. |
| [Vilmart, Theorem 5.3](https://arxiv.org/pdf/2307.14223#page=19) | Equational completeness for the Toffoli–Hadamard fragment | Completeness leaves open the cost of a derivation. The rank-two and rank-three examples rule out a first common-radical deletion only. |
| [Gold, power-sequence cross correlation](https://doi.org/10.1109/TIT.1968.1054106) | Binary-field cube map | The field family is classical. The specific issue is the obstruction to global affine cancellation and the degree required for cleanup on the fixed locus. |
| [Bravyi, Gosset and Liu, p. 2](https://arxiv.org/pdf/2112.08499#page=2) | Prefix sampling from output marginals and a different route through subcircuit amplitudes | Theorem 6.2 charges the integer prefix masses of a final cubic history in terms of `d`. |

## Strongest examples and boundaries

The five-variable rank-two and six-variable rank-three examples have zero common cubic radical yet admit productive affine quotienting. Their tensor products give scalable, automatically recognized examples for the narrow finder. They provide a reproducible mechanism test; a comparison against existing rewriters requires naturally specified circuits beyond these products.

For `Tr(a b³)` in odd field dimension at least five, the displayed presentation has no productive global affine cancellation although its endpoint amplitude is `1[b=0]`. The output itself is elementary. The obstruction concerns the proposed move in the given coordinates.

Positive-survivor exact counting retains its specific reduction and circuit provenance. Constant-additive sampling can be easy on that example, so its exact-counting boundary does not establish hardness for the promised decision problem.

## Reproduction

Run from the repository root.

```bash
python3 tests/affine_cancellation/test_cancellation.py --json papers/affine_cancellation/verification.json
python3 papers/build.py affine_cancellation
```

The [current test record](verification.json) reports 26 groups. New exact checks compare prefix masses with independent circuit propagation, enumerate every random ticket for a nonuniform eight-outcome law, preserve affine offsets and redundant outputs after quotienting, and exercise normalization and work caps. The 40-output zero-hidden-dimension test completes with 41 Gauss calls.

## Open questions

1. Does the saturation step force agreement on every image coset, and does the kernel update account for `rank(M|K)`?
2. Does the separate argument in field dimension five rule out every productive global affine move covered by Theorem 5.1?
3. What work and intermediate sizes do existing rewriters need on the higher-rank examples, allowing changes of variables?
4. Can one find a general rank-two or rank-three witness efficiently, beyond the separated cores in Proposition 4.5?
