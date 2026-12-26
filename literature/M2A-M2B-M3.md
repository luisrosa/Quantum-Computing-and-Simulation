# Weighted sums, Pauli paths and circuit reconstruction

Literature and attribution decisions · 25 December 2026

| Manuscript | Contribution relative to the cited work | Closest overlap |
|---|---|---|
| [M2A](../papers/weighted_quadratic/main.pdf) | A deterministic additive cost at a specified cut, using the absolute mass left after exact cancellation on an affine fiber | Disjoint-minor interpolation, code trellises, linear-layout Fourier contraction and reduction of negativity by merging |
| [M2B](../papers/pauli_contraction/main.pdf) | A computable parameter for one Pauli expectation and an algorithm that either certifies a small value or evaluates it exactly | Weighted encodings, relational consistency, disjoint-clause counting and M2A's packing argument |
| [M3](../papers/clifford_reconstruction/main.pdf) | A bound that charges for producing all attempted circuit values and derivatives, then certifies the reconstruction from the successes | Rotation folding, near-Clifford expansions, trigonometric Hermite interpolation and recovery of missing samples |

We credit an earlier result whenever it gives the same step under the same assumptions, including direct specializations expressed in different vocabulary. Dates refer to public records. First posting dates refer to the work as a whole. The numbered statements cited here refer to the indicated versions. The dates on the drafts alone do not establish when anyone first made a result public.

## M2A · Where the saving occurs

### What a cut knows

At a cut between complete blocks, split the constraints into $D_P,D_F$ and write $C$ for the cross term of the Boolean phase. The two parts of the width are

$$
\sigma=\operatorname{rank}D_P+\operatorname{rank}D_F-\operatorname{rank}D,
\qquad
\rho=\operatorname{rank}(N_P^\top C N_F).
$$

The columns of $N_P,N_F$ span the respective kernels. The first number counts shared syndrome bits. The second counts the independent characters still visible when future variables satisfy a fixed syndrome.

Three specializations delimit the contribution.

- **Zero cross term.** The first number is the dimension of the intersection of the two images. This is the conventional trellis connectivity parameter in [Kashyap, §2.2, 2007](https://arxiv.org/abs/0705.1384). Changing the names of the two sides leaves that result intact.
- **No constraints.** The second number becomes ordinary binary cut rank. [De Colnet et al., Theorem 3, v2, August 2026](https://arxiv.org/pdf/2605.29944v2#page=19) already aggregate characters in a linear layout with a base-two exponential in its width. Their §3.3 also combines width and stabilizer techniques. [Kuyanov and Kissinger, v2, November 2026](https://arxiv.org/abs/2603.06764v2) give a related algorithm on graph-like ZX diagrams. Converting a block table to either representation can change the width and the input size.
- **All continuations.** Before local weighting, the normalized affine quadratic sign vector is a stabilizer state. [Fattal et al., Theorem 1, 2004](https://arxiv.org/pdf/quant-ph/0406168#page=3) give the bipartite stabilizer normal form. In M2A's coordinates one can see the rank directly. Each of the $2^\sigma$ disjoint syndrome blocks is a repeated Walsh matrix of rank $2^\rho$ up to row and column signs. Nonzero local entries only rescale rows or columns. This gives a useful formula for the full unfolding but supplies no lower bound for one fixed scalar.

For the algorithm, two characters that agree on the future kernel can differ by a sign on a translated fiber. That sign has to enter the merged coefficient. A comparison that keeps raw characters after solving the affine equations would miss a standard simplification. A stronger comparison gives both algorithms the equations, the same order and the freedom to simplify first.

### A direct precedent for the completion proof

[Keil, Lemma 4.2, 2013](https://arxiv.org/pdf/1308.6680#page=10) obtains a low-rank expression up to a diagonal correction from an invertible off-diagonal minor. [Karam, Proposition 4.1, v3, October 2026](https://arxiv.org/pdf/2207.08030v3#page=13) proves the disjoint-rank bound over a field and credits Lisa Sauermann for the proof sketch. The first version of Karam’s preprint dates to July 2022. The key formula in the matrix proof is exactly the interpolation used in M2A §4. For a disjoint invertible minor on $I,J$ and distinct unused coordinates $u,v$,

$$
B_{uv}=B_{u,J}(B_{I,J})^{-1}B_{I,v}.
$$

Otherwise adjoining $u,v$ increases the rank. For this step, failure of every single extension suffices. Global maximal rank is unnecessary. When blocks contain one bit, symmetry of the interpolant on unused coordinates follows immediately from agreement off the diagonal. **The scalar completion step has a clear antecedent.**

In M2A, one pivot consumes its entire block. Two unused coordinates in the same block need not satisfy the formula. The rank-at-most-$r$ interpolant $L_0$ may therefore fail symmetry within a block. Over the binary field, $L_0+L_0^\top$ is block diagonal and alternating. Splitting each symplectic pair into a strictly triangular half gives a correction of total rank at most $r$. This explains the symmetric $2r$ bound on untouched blocks. The relevant extension is this block correction and its use in quadratic summation. For maximum cut rank the unsymmetrized interpolant already agrees across every cut of untouched blocks. Restoring the at most $2kr$ pivot coordinates gives the sharper bound $(2k+1)r$ recorded in the proof.

The other half of the argument needs a quantitative estimate for large pivots. [Gowers and Karam, Proposition 1.8, 2022](https://arxiv.org/pdf/2209.04932#page=7) relate restricted multilinear bias to partition rank. Over the binary field, a coordinate alphabet of size at least two is the whole field. An arbitrary nonuniform law inside a block need not split into coordinate laws. M2A §3 additionally allows phases on each side of a cut and retains an affine indicator by averaging over linear twists. The more closely related mapped-alphabet result in [Gowers and Karam, Proposition 4.6](https://arxiv.org/pdf/2209.04932#page=30) assumes $p\ge3$. We classify the Cauchy–Schwarz and Fourier arguments as standard. The contribution in M2A §3 is the explicit bound $|T|^2\le \exp(-2\eta^2r/k)$ under binary block parity probabilities, and $(1-2\eta^2)^r$ under full atom support. The selected columns belong to distinct blocks, so their character bounds multiply. The difference law on the row blocks supplies the rank-dependent probability estimate.

### What Theorem 6.2 adds

Absolute coefficient mass as a cost parameter has a long history. [Pashayan, Wallman and Bartlett, Eq. (11), 2015](https://arxiv.org/pdf/1503.07525v2#page=3) use negativity in a sampling bound. A closer comparison is [Koukoulekidis et al., Algorithm 1 and §4, Eq. (35), 2022](https://arxiv.org/pdf/2202.12114v2#page=8). Composing gates before sampling can decrease the negativity bound because terms cancel before absolute values are taken.

M2A fixes a complete-block cut $t$. After exact row merging, let $a_s$ be signed prefix coefficients, $m_j$ the absolute mass of table $j$ and $\kappa$ the external scalar. The error calculation uses

$$
B_t=|\kappa|\prod_{j>t}m_j\sum_s |a_s|.
$$

The decrease of $B_t$ follows from the triangle inequality. The substantive question is whether a residual algorithm can use the smaller budget without destroying the product law. The equations stay **inside** each normalized expectation. Conditioning the law itself could couple the blocks. If $B_t>\varepsilon$, set $p_t=\max(1,\lceil\log_2(B_t/\varepsilon)\rceil)$. Only suffix tables need spread. The full-support bound charges the actual prefix transitions and $S_t$ calls with exponential factor $2^{O(k(p_t+1)/\eta^2)}$. The weaker parity assumption costs another factor of $k$ in the exponent. Here $S_t$ is the number of surviving states.

**Attribution.** We assign the deterministic composition to Theorem 6.2. Its sign on a translated fiber, complete-block normalization and cost per surviving row specify where the saving occurs. With a common pivot order, every compatible residual row has the same rank tests. A right-hand side and a linear phase do not affect those tests. The procedure therefore either sums the rows exactly or certifies a small total value. The separate overlap recursion in §7 can mix exact and discarded branches.

The same cut gives a simple sampling baseline. Sample a surviving row proportionally to $|a_s|$, then draw suffix blocks independently from their normalized absolute tables. Use the row and table signs, the phase and the affine indicator, scaled by $B_t$. This unbiased estimator is bounded in magnitude by $B_t$. A standard concentration bound gives $O((B_t/\varepsilon)^2\log(2/\delta))$ samples at failure probability $\delta$, plus prefix and sampling costs. This comparison follows directly from the representation. It clarifies why determinism and a certified answer matter here. For a runtime claim, compare the same cut against this estimator, exact completion and direct additive evaluation, charging every attempted cut.

## M2B · From a supplied circuit to an exact answer or a magnitude certificate

### From Pauli paths to a small constraint system

[Rall et al., 2019](https://arxiv.org/abs/1901.09070v2) develop Pauli propagation. [Mei, Bonsangue and Laarman, §3.2 and Example 7, 2024](https://arxiv.org/pdf/2403.07197#page=14) encode Clifford+T simulation with final Pauli measurement as weighted model counting. [Rudolph et al., Figure 5, v2, May 2026](https://arxiv.org/html/2505.21606v2) merge paths ending at the same current Pauli string. Those works eliminate broad claims for propagation, Boolean encoding or path merging.

M2B Theorem 3.2 groups events that see the same row space on the present affine fiber. Change all of their output coordinates to one basis including the offsets, intersect the allowed relations, take the affine hull and pull it back. Repeat if the dimension drops. Intersecting two different three-point subsets of a binary plane leaves two points, hence a line. Taking their affine hulls first leaves the entire plane. This is a simple instance of information lost by early relaxation. [Karakashian et al., AAAI 2010](https://cdn.aaai.org/ojs/7535/7535-13-11065-1-2-20201228.pdf) give the broader relational consistency setting. We credit relational intersection to prior constraint processing. Theorem 3.2 supplies its circuit-specific use on row spaces that are recomputed after each proper restriction, with inclusion in the single-event relaxation. The complementary split count then determines the common attenuation.

### The shared counting argument and the stronger output

[Trevisan, ECCC TR02-069, original report, p. 2, 2002](https://eccc.weizmann.ac.il/report/2002/069/download/) uses a maximal collection of disjoint clauses. Many disjoint clauses make the count small. Otherwise fixing their variables reduces the width of the remainder. The same two cases drive M2A §7 and M2B §3. Replacing disjoint variables by a direct sum of row spaces gives independence under the uniform law on the affine parameters.

There is also an internal implication. After grouping, a weight factor takes values $1$ and $2^{-a/2}$ with $a\ge1$. The plane factors are indicators. Thus M2A's recursive packing result applies with $k=2$ and, for instance, rational attenuation gap $\eta=1/4$. With $d$ free bits and common attenuation $2^{-h_0/2}$ it already gives the additive dependence $2^{O(e+p)}$ up to polynomial factors, where $e=\max(0,d-\lfloor h_0/2\rfloor)$. We count this exponent once, as a specialization of the direct-sum argument.

**M2B Theorem 3.8 contributes the guarantee for the entire sum.** A large packing certifies that the whole answer has magnitude at most $2^{-p}$. If the packing terminates first, its span fixes each remaining weight direction and meets each unresolved plane. On a binary line every nonempty allowed set is affine. Theorem 3.5 can therefore evaluate all remaining slices exactly after one conditioning step. Generic recursive approximation can instead discard some branches and retain others. At $p=2$ and $|E|\ge1/3$, the small-answer case is impossible. The cost still depends on $e$.

### Fourier and code claims

[Forney and Vontobel, normal factor graph duality theorem, 2011](https://arxiv.org/pdf/1102.0316#page=6) give the general transform identity. M2B Corollary 4.1 accounts for the Gauss factor and the absolute masses of the transformed local tables. Theorem 4.3 gives a decrease of at least $\tfrac{t}{2}\log_2(4/3)$ in that logarithmic bound under its specified $t$ changes. Proposition 5.4 fixes the scalar, summation space and local magnitudes. Canceling adjacent inverse gates changes the representation and escapes that lower bound.

[Knill and Laflamme, 1999](https://arxiv.org/abs/quant-ph/9909094) connect signed enumerators and quantum computation. [Shepherd, §§2.2 and 3.4, Theorems 1–2, 2010](https://arxiv.org/pdf/1005.1744#page=9) already relates commuting circuits, code weights and parity correlations. [Vyalyi, Theorem 1, 2003](https://arxiv.org/pdf/cs/0304044#page=2) supplies the counting complexity. M2B Theorem 5.1 gives a particular realization of $2^{-\operatorname{rank}M}W_{\operatorname{im} M}(1/\sqrt 2)$ with zero deficit. Even without the circuit, selecting $r$ independent rows of $M$ bounds the average by $((1+1/\sqrt2)/2)^r$. Small rank permits direct enumeration. The example's value is the comparison of several costs on the same gate list. Its counting reduction requires exact oracle answers.

## M3 · Cost and accuracy of reconstruction

### Generating a sample

[Amy and Gheorghiu, p. 8 and Figure 3, v2, 2020](https://arxiv.org/pdf/1912.06070v2#page=8) already perform Clifford-based rotation folding. M3 Theorem 3.1 applies conjugation and merging to the doubled word around one propagated Clifford observable. Joint commutation allows rotations to be collected by signed axis. Global phases matter because the resulting words are added. The cosine family in the paper also simplifies symbolically, so the displayed gate count alone is a weak comparison.

[Begušić, Hejazi and Chan, 2023 preprint](https://arxiv.org/abs/2306.04797v2) use a truncated expansion for observables. [Meyer et al., pp. 3–4 and Appendix E, v3, May 2026](https://arxiv.org/pdf/2507.06344v3#page=3) compute Taylor data at Clifford points. In M3 Theorem 4.1, each attempted node yields all derivatives through order $r$ within the requested accuracy, or the whole node is lost. An explicit cap $K$ allows residual non-Clifford expansions per branch. Theorem 2.2 charges the $M$ attempts, including failures, with factor $M2^{K+1}\binom{2m+r}{r}$ before polynomial bit costs for $m$ rotations. The deformation and its degree certificate are inputs. Small degree alone offers no efficient way to find affordable samples.

### Interpolating the data

| Prior result | Consequence for the claim |
|---|---|
| [Wierichs et al., §3.1, v3, 2022](https://arxiv.org/pdf/2107.12390v3#page=5) and [Simon et al., v4, 2024](https://arxiv.org/abs/2310.04396v4) | Reconstruction from $2D+1$ distinct values in the degree-$D$ setting and black-box interpolation both predate M3. |
| [Berrut and Welscher, 2007](https://doi.org/10.1016/j.acha.2007.01.004) and [Poghosyan, pp. 13–14, 2010](https://arar.sci.am/Content/46387/file_0.pdf) | Equidistant trigonometric Hermite interpolation already covers values and slopes, and Poghosyan explicitly handles arbitrarily high uniform derivative orders on odd grids using Fourier transforms. |
| [Del Prete, Theorem 4.2 and Proposition 4.4, v2, 2009](https://arxiv.org/pdf/0811.0149v2#page=14) and [Brianzi and Del Prete, §§3–5, 2010](https://arxiv.org/pdf/1009.2028) | Derivative oversampling, missing samples and conditioning have prior theory for band-limited functions on the real line. These results have different sampling domains and erasure assumptions from a finite periodic grid of circuit data. |

[Gautschi, Theorem 1, 1962](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=3) bounds inverse Vandermonde row sums by products of $(1+|x_j|)/|x_i-x_j|$. This is the coefficient inequality behind the complete-grid proof for each alias class in Theorem 5.3. We treat that inequality, interpolation uniqueness and the precision scaling from separated points as applications of established methods.

For the value-only case, multiply a degree-$D$ trigonometric polynomial by $z^D$ on the unit circle. This produces a polynomial of degree at most $2D$. Distinct nodes on the half-shifted grid have chord distance at least $4/M$ for $M\ge2$. At the target each numerator factor of a Lagrange weight has magnitude at most two. The crude bound $(M/2)^{2D}$ already implies the precision scaling of Theorem 5.5. The practical question is the cost of supplying those extra bits.

For a complete grid with derivatives, let $d=2D+1$ and $\kappa_r=(r+1)^{-r-1/2}$. Theorem 5.3 uses $M(r+1)\ge d$ and $b(r+1)d/M\le\kappa_r^2/2$ for $b$ missing nodes. Each lost node removes $r+1$ rows with squared norm at most $d$ each. Subtracting their total squared norms from the complete-grid lower frame bound explains the erasure condition. It is sufficient and can be conservative. For example, one lost node at $r=1$ already requires $M\ge32d$ under that test.

In fact, whenever $b\ge1$ this sufficient condition implies $M\ge2bd$. The available values alone therefore meet the stable value-only test. We assign the reduction to $\lceil d/(r+1)\rceil$ sample locations to the complete grid only. Also, under the circuit's integer slopes a shift by $\pi$ only changes the global sign. This gives half the nominal frequency range after rescaling the angle. The rescaled grid can change which attempts succeed.

**Attribution.** Theorem 2.2 contributes the combined certificate for supplied circuit syntax, all attempts, finite precision and the actual surviving data. The Hermite estimate is a finite-grid specialization of established sampling and matrix arguments. For a comparison, keep the same simplified circuit, angle family, target error and node cap. Measure successful nodes, work spent on erasures, sizes of actual reconstruction weights and total bit work. Compare direct evaluation at zero, value-only interpolation and normalized derivatives. The accuracy required for a poor subset can overwhelm its apparent savings in sample count.

The implementation also offers a single optional solve when a surviving set misses the sufficient coverage bound. A proposed set of weights must pass the same interval residual and data-error test. This a posteriori test does not extend the uniform frame theorem. The erasure controls in the benchmark deliberately suppress otherwise available data.

## Search record and limits

The search covered public arXiv records and full texts, ECCC reports, publisher pages and author-hosted papers. The following searches cover the main comparisons.

- M2A — “disjoint rank essential rank matrix diagonal”, “off-diagonal rank quadratic forms”, “restricted multilinear bias”, “linear-layout Fourier DP”, “quasiprobability gate merging negativity”.
- M2B — “Clifford+T weighted model counting Pauli”, “merging Pauli paths”, “relational consistency constraints”, “maximal disjoint clauses deterministic k-DNF”, “binary matroids X-program weight enumerator”.
- M3 — “rotation folding Clifford”, “Taylor coefficients Clifford points”, “equidistant Hermite trigonometric interpolation higher derivatives”, “missing derivative samples oversampling” and “finite Fourier grid Vandermonde conditioning”.

Additional checks covered matrix completion with missing diagonal blocks, bias under mapped alphabets, affine and parity constraints in counting, sparse Pauli propagation, derivative oversampling with erasures, and norm bounds on inverse Vandermonde matrices. We compared the declared inputs, output guarantees and charged work. These decisions attribute each result relative to the named precedents. They establish neither universal priority nor a runtime advantage over an optimized simulator.
