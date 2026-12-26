# Affine cancellation and normalized quotients of quantum histories

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Chronology review](../../literature/M1-chronology.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Source](main.tex) · [Reproduction](README.md)

## Theorem E.1 and the choice of presentation

For each nonzero hidden subspace $L$, require a single direction $e$ such that $\Delta_e\Delta_\ell f$ is constant on the history space for all $\ell\in L$, with at least one of these constants equal to one. The condition implies balance by considering lines. Every history obtained from a basis input with one bit per Hadamard in an $H,Z,CZ,CCZ$ circuit has it. A cubic test by repeated binary linear algebra returns either witnesses or a failing subspace.

The new step is to factor a **specified** productive endpoint-preserving rank-$r$ affine cancellation into $r$ rank-one steps giving its own fixed-set quotient. The factorization concerns successive reductions of the history space. A witness that moves the bit set to zero need not restrict to the quotient. The proof lifts hidden directions to the graph of the witness functional, where a second witness can be corrected without changing its mixed differences. This proves inheritance. Two rank-one reductions either commute or identify the same surviving intersection. Thus every maximal sequence of these moves from the given input gives one terminal class up to affine relabeling. See [the detailed attribution and limitations](../../literature/M1-chronology.md), especially the comparison to Amy and Stinchcombe's local joining proof.

In the contracted example, preserving the output and fixing its positive fiber force the displacement to have the form $Tb$. The cubic sign identity then forces $T=0$ or $T=I$. Thus the rank-three move is the only productive endpoint-preserving one. Expanding the reversible gates gives a sixteen-bit literal history reducible by eight rank-one steps. This is a distinction between presentations of the same physical circuit. The condition imposes no bound on terminal hidden dimension, as witnessed by independent copies of $a(x+yz)$ with output $(x,y,z)$.

## The normalized quotient

The input is a fixed-degree Boolean ANF phase `f : F₂ᵗ → F₂` and an affine endpoint map `π(u)=x₀+Au`. Put `K=ker(A)`, `d=dim(K)` and `b=rank(A)`. Balance means `E_u (-1)^(f(u+h)+f(u)) = 1[h=0]` for every `h∈K`. It is stronger than normalization of the represented state.

For a supplied endpoint-preserving affine sign-reversing involution `τ(u)=u+Mu+β`, let `r=rank(M)` and `q=rank(M|K)`. Theorem 3.1 proves that the fixed set is nonempty, its phase is constant on `im(M)` cosets, and the quotient preserves **every normalized endpoint amplitude**, balance, and the phase-degree bound. Its dimensions are

$$
t'=t-2r,\qquad d'=d-r-q,\qquad b'=b-r+q.
$$

Verification and construction are polynomial for fixed degree. Complete rank-one discovery is proved for balanced cubics. The rank-three finder is complete for the stated separated six-variable cores only. General higher-rank discovery has a separate cost and is not supplied by the verifier.

Theorem 6.1 checks endpoint preservation at **every step**. The shear $(a,b)\mapsto(a+b,b)$ reverses the signs of $ab$ when $b=1$ but moves two different outputs when $\pi$ is the identity. The verifier excludes it by the test $AM=0$.

## Exact sampling under the cubic hypothesis

Theorem 6.2 applies to a normalized cubic history with hidden dimension `d`. For an affine output event `C`,

$$
N_C=2^t p(C)=\sum_{h\in K}\sum_{u:\pi(u)\in C}(-1)^{f(u+h)+f(u)}.
$$

Each inner sum is a quadratic Gauss sum on an affine space. At most `2**d` calls compute a prefix numerator. One uniform `t`-bit ticket and `rank(A)` exact interval splits give exact sampling in **bounded** `2**d * poly(N)` work. The implementation additionally checks normalization. Its total cap is `(rank(A)+1)*2**d` Gauss calls.

The executable functions are `endpoint_mass_numerator` and `sample_terminal_endpoint` in `code/affine_cancellation/cancellation.py` in this repository. The injected `draw_bits(t)` interface must return a uniform integer in `[0,2**t)` for the sampling guarantee. No random real oracle or probabilistic retry bound is hidden in the statement.

## Closest primary comparisons

| Primary result | Shared setting | Attribution and scope |
|---|---|---|
| [Montanaro, Proposition 1](https://arxiv.org/pdf/1607.08473#page=3) | Circuit amplitudes as low-degree Boolean exponential sums | We use this representation and prove a translation invariant under extraction and quotienting. |
| [Amy, Eq. (1)](https://arxiv.org/pdf/2306.16369#page=1) | Balanced path sums have equal path magnitudes | Here balance imposes separate correlation equations for all nonzero shifts in `K`. Equal magnitudes alone do not imply them. |
| [Carlet, §6.1.21](https://doi.org/10.1017/9781108606806) | Constancy on one half-dimensional flat of a normal bent function implies balance on its other translates | We start from cancellation off a fixed set, require orthogonality only for hidden shifts and derive constancy together with inherited balance. |
| [Amy and Stinchcombe, Definition 10](https://arxiv.org/pdf/2408.02778#page=11) | The Hadamard-pair rewrite in a restricted symbolic system | In adapted coordinates the rank-one summation has this form. We characterize the available directions by a linear system for balanced cubics. |
| [Amy and Stinchcombe, Lemma 17 and Theorem 19](https://arxiv.org/pdf/2408.02778#page=20) | Local joining and confluence modulo simple equivalence | The common-kernel argument is a precedent for the rank-one case. Theorem E.1 also factors a supplied higher-rank cancellation and identifies the surviving cosets. |
| [Vilmart, Theorem 5.3](https://arxiv.org/pdf/2307.14223#page=19) | Equational completeness for the Toffoli–Hadamard fragment | Completeness leaves open the cost of a derivation. The rank-two and rank-three examples rule out a first common-radical deletion only. |
| [Gold, power-sequence cross correlation](https://doi.org/10.1109/TIT.1968.1054106) | Binary-field cube map | The field family is classical. We prove the obstruction to global endpoint-preserving affine cancellation and determine the minimum degree for cleanup fixing exactly the stated fiber. |
| [Bravyi, Gosset and Liu, p. 2](https://arxiv.org/pdf/2112.08499#page=2) | Prefix sampling from output marginals and a different route through subcircuit amplitudes | Theorem 6.2 charges the integer prefix masses of a final cubic history in terms of `d`. |

## Strongest examples and boundaries

The five-variable rank-two and six-variable rank-three examples have zero common cubic radical yet admit productive affine quotienting. The implemented recognizer covers coordinate-permuted products of the six-variable rank-three example. With a supplied rank-$r$ shear, branching on its $r$ control bits also reduces the sum in at most $2^r$ branches. The separation is from starting with a rank-one move on the unsplit history.

For `Tr(a b³)` in odd field dimension at least five, the displayed presentation has no productive endpoint-preserving affine cancellation although its endpoint amplitude is `1[b=0]`. The output itself is elementary. The obstruction concerns the proposed move in the given coordinates.

Positive-survivor exact counting retains its specific reduction and circuit provenance. Constant-additive sampling can be easy on that example, so its exact-counting boundary does not establish hardness for the promised decision problem.

## Reproduction

Run from the repository root.

```bash
python3 -B -m unittest discover -s tests/affine_cancellation
python3 papers/build.py affine_cancellation
```

The [verification record for the original module](verification.json) reports 26 groups. Discovery adds [four checks of Appendix E](../../tests/affine_cancellation/test_chronology.py), bringing the total to 30. New exact checks compare prefix masses with independent circuit propagation, enumerate every random ticket for a nonuniform eight-outcome law, preserve affine offsets and redundant outputs after quotienting, and exercise normalization and work caps. The 40-output zero-hidden-dimension test completes with 41 Gauss calls.

## Scope of the obstruction

If $m\ge7$, the component rank forces a displacement rank at least four, contradicting the cubic degree bound. At $m=5$, a surviving candidate would have a two-dimensional kernel whose cube image is linear. For independent $x,y$ in that kernel, $(x+y)^3+x^3+y^3=xy(x+y)\ne0$ contradicts linearity of the four-point image. Thus the theorem excludes every productive endpoint-preserving affine cancellation. Invertible affine changes of variables preserve that conclusion by conjugation when we transport the endpoint map as well.

The verifier accepts supplied higher-rank witnesses. General efficient discovery beyond the separated examples and comparisons of rewrite lengths are separate algorithmic problems.
