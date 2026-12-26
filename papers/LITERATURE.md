# Which claims appear to be new?

[Manuscripts and review questions](README.md) · [Preprint chronology](../literature/PREPRINTS.md) · Literature assessment of 25 December 2026

I compared the assumptions, output, accuracy, representation and construction cost of each claim with the closest papers I could identify. A result may look different when written in terms of circuits, matrices or polynomial phases and still be the same theorem. The distinctions below are what I would ask another researcher to check first.

| Paper | Strongest candidate | What I would credit to earlier work |
|---|---|---|
| M1 | Normalized quotient with inherited cancellation identities | Circuit polynomials and path rewrites |
| M2A | Precision after affine row merging, with a cost for each remaining call | Code trellises, linear-layout evaluation and hybrid contraction |
| M2B | Cost of grouped path constraints and their Fourier representations | Pauli propagation, weighted encodings and Fourier duality |
| M3 | Precision and work accounting when complete evaluation nodes fail | Rotation merging and trigonometric interpolation |
| M4 | Finding a rank-two subspace at bounded codimension | Classification of such spaces and Gaussian marginalization |
| M5 | Deterministic construction from implicit sums of quadratic signs | Projection error, core assembly and a trace statistic |
| M6 | Lower bound on the sum of two representation types under cancellation | The quantitative CCZ bound and individual representation lower bounds |
| M7 | Dual-basis recognition with the lower-degree exclusions enforced | Single-form decomposition, constraint algorithms and graph hardness |

[Detailed priority comparison, matched assumptions and search record](../literature/README.md)

## Search scope

I searched arXiv, scholarly indexes and primary publisher pages by the mathematical operation and by alternative descriptions of the same task. Search families included path-sum simplification, code trellises, rank-width and quadratic sums of powers, Pauli propagation, weighted model counting, trigonometric reconstruction, alternating matrix spaces, tensor-train sketching, pivoted Cholesky, hybrid stabilizer networks and simultaneous decomposition of forms. The comparisons include preprints. A pointer to a precise theorem with the same hypotheses would change these judgments. This is a targeted assessment, with no claim to exhaust the literature or establish priority.

## M1 · Affine cancellation

**Best candidate for a distinct result.** [Theorem 3.1](affine_cancellation/main.pdf) starts with a supplied affine sign-reversing involution preserving the output. Orthogonality under every nonzero translation in the endpoint kernel forces the surviving signs to agree on image cosets. The quotient removes twice the displacement rank, preserves every normalized amplitude and inherits the orthogonality needed for another step. [Amy, Eq. (1)](https://arxiv.org/pdf/2306.16369#page=1) uses *balanced* for equal path magnitudes. Equal magnitude alone supplies none of those correlation identities.

**Where earlier work reaches.** [Montanaro, Proposition 1](https://arxiv.org/pdf/1607.08473#page=3) gives the circuit polynomial. The rank-one sum in adapted coordinates uses the Hadamard-pair rule in [Amy and Stinchcombe, Definition 10](https://arxiv.org/pdf/2408.02778#page=11). [Vilmart, Theorem 5.3](https://arxiv.org/pdf/2307.14223#page=19) already gives equational completeness for the Toffoli–Hadamard fragment. The question left for comparison is the cost of the derivation and the intermediate representations. The rank-two and rank-three examples only exclude a first common-radical deletion. Likewise, [Gold's classical family](https://doi.org/10.1109/TIT.1968.1054106) supplies the cube map. Theorem 5.1 concerns a specific class of moves in fixed coordinates.

**Judgment.** The quotient and the obstruction are plausible separate structural contributions. I found no statement in these sources that gives the same inherited quotient from the same hypotheses. I would make no priority or simulator-speed claim from that search. [Review questions](affine_cancellation/REVIEW.md)

## M2A · Exact and additive contraction of weighted quadratic sums

**Nearest overlap.** [Kashyap, Section 2.2](https://arxiv.org/abs/0705.1384) gives the syndrome contribution to the width. [De Colnet et al., Theorem 3 and Section 3.3](https://arxiv.org/pdf/2605.29944v2) already have a linear-layout Fourier algorithm with a base-two dependence on width and switches to stabilizer representations. [Kuyanov and Kissinger](https://arxiv.org/abs/2603.06764) work from rank decompositions of graph-like ZX diagrams. A general claim of inventing hybrid contraction or a rank-based dynamic program would overstate the result.

**Where the comparison changes.** In [Sections 5–6](weighted_quadratic/main.pdf), two prefixes can induce proportional rows on the remaining affine space. The sign from choosing an affine representative goes into the coefficient. I take absolute values after adding those coefficients. [Pashayan, Wallman and Bartlett](https://arxiv.org/abs/1503.07525) already make sampling cost depend on absolute mass. Here the resulting mass sets the deterministic accuracy of each remaining call, and the original equations remain inside the sum. Only the remaining blocks require spread. Figure 1 isolates how much precision that can save.

**Judgment.** The most defensible contribution is the explicit cost of this composition under the rational Boolean-sign assumptions of Theorem 6.2. The interpolation for scalar blocks has precedents in [Keil, Lemma 4.2](https://arxiv.org/pdf/1308.6680#page=10) and [Karam, Proposition 4.1](https://arxiv.org/pdf/2207.08030#page=13). The code-width identity alone would be a weak lead. A time advantage would require charging all candidate orders, simplification and conversion at equal error. [Review questions](weighted_quadratic/REVIEW.md)

## M2B · Structured contraction of Clifford+T circuit expectations

**What is already available?** [Rall et al.](https://arxiv.org/abs/1901.09070) propagate Pauli observables. [Rudolph et al., Figure 5](https://arxiv.org/pdf/2505.21606#page=12) explicitly merge identical current strings by adding coefficients. [Mei, Bonsangue and Laarman](https://arxiv.org/abs/2403.07197) encode Clifford+T simulation by weighted model counting. [Forney and Vontobel](https://arxiv.org/abs/1102.0316) give the underlying factor-graph duality. The representation of quantum computations by signed enumerators also has a long history, including [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9909094).

**What I would test.** In [Theorem 3.2](pauli_contraction/main.pdf), two constraints can observe the same row space on the endpoint fiber even though their histories differ. Intersecting their allowed sets can force an equality that separate affine hulls lose. Theorems 3.5 and 3.8 then price the remaining exact and additive calculations. The Fourier calculation charges the transformed weights. A circuit that cancels immediately can still have a poor bound in those coordinates.

**Judgment.** The contribution worth testing is the combination of the grouped representation and the resulting cost certificates. Intersecting sets, changing Fourier coordinates and merging equal strings are familiar operations. Compare against a solver allowed to simplify the same circuit before encoding it. The main overlap with M2A is the independent-block estimate, derived locally in Appendix C for the Fourier tables. It should count once across the pair. [Review questions](pauli_contraction/REVIEW.md)

## M3 · Relative Clifford reconstruction

**Substantial overlap at both ends.** [Amy and Gheorghiu](https://arxiv.org/pdf/1912.06070#page=8) already fold rotations by Clifford conjugation and merging. [Begušić, Hejazi and Chan](https://doi.org/10.1063/5.0269149) truncate Heisenberg Pauli expansions. [Meyer et al.](https://arxiv.org/pdf/2507.06344#page=3) compute Taylor coefficients at Clifford points for local approximation. [Wierichs et al., §3.1](https://arxiv.org/pdf/2107.12390#page=5) explicitly recover a degree-\(D\) response from \(2D+1\) distinct values. [Simon et al.](https://doi.org/10.1137/23M1609543) study black-box query interpolation. [Berrut and Welscher](https://doi.org/10.1016/j.acha.2007.01.004) treat equidistant values and first derivatives.

**Judgment.** The strongest case is a synthesis with a checkable error guarantee. [Theorem 2.2](clifford_reconstruction/main.pdf) accounts for every attempted branch of a supplied one-parameter circuit. A failed branch erases its entire node. Theorems 5.3 and 5.5 distinguish stable recovery with missing jets from value-only recovery that can require much higher precision. Neither interpolation nor merging rotations is a good standalone novelty claim. The cosine example also simplifies directly. A convincing comparison would hold the observable, target error and gate list fixed, simplify the baseline first, then charge both methods for failed evaluations and precision. [Review questions](clifford_reconstruction/REVIEW.md)

## M4 · Quadratic compatibility

See also the [supplemental search argument](../literature/M1-M4-M7.md#supplemental-observation-pending-review) and its independent finite checks. The comparison here concerns the manuscript algorithm.

**The most specific claim to check is Theorem 5.4.** Given a basis of a binary alternating matrix space and a cap \(c\), [M4](quadratic_compatibility/main.pdf) tests whether it contains a subspace of codimension at most \(c\) in which *every* form has rank at most two. It returns a basis when one exists, in \(2^{2c+O(1)}\operatorname{poly}(N)\) work. [Ghorpade, Patil and Pillai, Theorem 6](https://arxiv.org/pdf/0710.5161#page=5) classify spaces already having that property. The common-factor and three-dimensional cases, and much of the zero-defect argument, follow directly from that classification. [Cai, Guo and Williams, Theorem 1.1](https://arxiv.org/pdf/1307.7430#page=2) search for a holographic transformation of a finite signature set, a different input and witness.

**What the search buys.** [De Colnet et al., Lemma 3(iv)](https://arxiv.org/pdf/2605.29944#page=21) and [Geerts et al., Proposition 7.1](https://arxiv.org/pdf/2610.00547#page=35) already give marginalization with free variables for a quadratic phase on affine support. M4's Lemma 6.3 is the binary-sign version with its scalar tracked explicitly. The interesting step in Theorem 6.4 comes earlier, converting the *quadratic constraints* into at most \(4\cdot2^c\) signed terms, each then amenable to that familiar operation. The sampling argument uses the standard prefix approach described by [Bravyi, Gosset and Liu](https://arxiv.org/pdf/2112.08499#page=2).

**Judgment.** The bounded-codimension search looks like a plausible distinct parameterized result. Priority is unresolved, particularly for equivalent subspace searches in exterior algebra. The term bound alone does not establish a speedup. For one query direct expansion may avoid a larger search cost. Compare both setup and repeated affine queries on the same input. [Review questions](quadratic_compatibility/REVIEW.md)

## M5 · Constructing tensor trains from Gaussian sums

**A direct overlap.** [Shi, Ruth and Townsend, Theorem 3.2](https://arxiv.org/pdf/2111.10448#page=6) already assemble neighboring orthonormal bases into train cores. Equations (3.1) and (3.2) give the construction and the sum of squared losses on the original unfoldings. [Oseledets and Tyrtyshnikov](https://doi.org/10.1016/j.laa.2009.07.024), [Savostyanov](https://arxiv.org/abs/1305.1818) and [Qin et al.](https://arxiv.org/abs/2207.04327) cover TT-cross interpolation and its error analysis. [Chen et al., Eq. (5.3)](https://arxiv.org/pdf/2207.06503#page=20) give the same one-step trace decrease in expectation for randomly pivoted Cholesky on the column Gram matrix.

The same column score appears in [Fornace and Lindsey, §3.1](https://arxiv.org/abs/2407.01698v2). For recognition from an explicit train, the [earlier fourth-moment method](../literature/M5-M6.md) already decides the stabilizer question.

**What remains.** What if I cannot afford to write down a single column? [Lemma 5.1 and Theorem 5.4](gaussian_tensor_trains/main.pdf) select original columns deterministically from a list of real quadratic signs on affine supports. They retain the addresses and compute the Gram matrices and adjacent overlaps within the original field. [Van den Nest et al.](https://arxiv.org/abs/quant-ph/0608060) construct tree descriptions of graph states at low Schmidt-rank width. Here several summands can cancel, and the order is fixed.

**Judgment.** There is a credible contribution in constructing and checking the approximation from this succinct input. I would avoid claiming the projection theorem, the core formula or the trace statistic as new. Compare the cost of discovering the columns and verifying the error against an implicit-input implementation of the earlier methods. The guarantee is for one conversion. [Review questions](gaussian_tensor_trains/REVIEW.md)

## M6 · Lower bounds for a sum of two representations

**What changes when I add the vectors?** [Masot-Llima and Garcia-Saez](https://arxiv.org/abs/2403.08724) encode coefficients in a stabilizer basis. [Shao et al., Theorem 2 and Section IV](https://arxiv.org/html/2612.05603v1) already give bond lower bounds for explicit hypergraph states with Clifford optimization. Their convex mixtures omit the interference between two added vectors. In the other direction, a global Clifford can invalidate the physical cut used in [Theorem 4](mixed_representation/main.pdf).

**Closest linear algebra.** The squared-minor identity in Lemma 2 follows from Cauchy–Binet and from the projection formula of [Bloch and Karp, Lemma 4.11](https://arxiv.org/pdf/2109.04558#page=27). [Rambhatla, Li and Haupt](https://arxiv.org/pdf/1902.08171) study recovery of a low-rank matrix plus a component sparse in a dictionary, with a global sparsity constraint. Lemma 2 bounds distance to every allowed sum with a separate budget on each fiber. It controls the number of dictionary terms after eliminating the low-rank component even if the two terms nearly cancel.

**Judgment.** The product bound for one physical tree or train plus an independent stabilizer sum appears distinctive among these comparisons. Its quantitative input comes from the all-length CCZ inequality of [Labib and Russo, Theorem 1, v1](https://arxiv.org/html/2612.22763v1), which uses [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). The fixed-error asymptotic statement alone would not give the finite estimate. The most useful independent checks are the fiberwise distance inequality and its use on the same slices as the cut bound. Proposition 3 proves the scalar identity without the external inequality. [Review questions](mixed_representation/REVIEW.md)

## M7 · Recognizing paired rectangular layouts

**Starting points.** [Huang et al., Theorem 1.2](https://doi.org/10.1016/j.laa.2023.05.012) connect direct summands with the center under a characteristic restriction. For binary forms the relevant uniqueness result is [Belitskii and Sergeichuk, Theorem 9(b)](https://arxiv.org/pdf/0710.0834#page=9). [Fang, Huang and Liao, Theorem 1.2](https://arxiv.org/pdf/2503.01205#page=2) treat simultaneous direct sums in common variables with a Jordan product that uses division by two. [Bei et al., Theorem 3 and Corollary 4](https://arxiv.org/pdf/1904.03950#page=5) already prove hardness of isotropic three-decomposition. [Cardoso et al., Theorem 4.2](https://doi.org/10.1016/j.dam.2008.01.021) supply the graph problem.

**What distinguishes this case?** [Theorems 3.1 and 6.1](hidden_layout/main.pdf) ask for dual changes of basis over the binary field with prescribed mixed terms. In Figure 1, adding the quadratic reversal terms changes the answer while both third differences stay fixed. Even a complete decomposition of each trilinear form misses that distinction. Once the Boolean constraints are known, standard bounded-treewidth methods apply, including the [decomposition algorithm of Bodlaender et al.](https://arxiv.org/abs/1304.6321).

**Judgment.** The specific paired equivalence and the reduction with disjoint triples on both sides look like plausible distinct results. A priority check should target recognition theorems that also enforce the lower-degree exclusions. Corollary 6.2 rules out extending this reduction directly to the large-overlap promise. The resulting hardness claim concerns existence of a layout, with no sign decision claimed. [Review questions](hidden_layout/REVIEW.md)
