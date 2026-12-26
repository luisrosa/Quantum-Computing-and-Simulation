# What we prove and what we use

[Eight papers](README.md) · [Author and AI contributions](../README.md#evidence-and-attribution) · [Evidence and search methods](../literature/README.md) · [Preprint chronology](../literature/PREPRINTS.md) · [Statement index](../formal/STATEMENTS.md)

We separate the mathematical result from the particular proof we use to obtain it. For example, earlier work already implies a polynomial decision test for a stabilizer state given tensor cores. The input in M5 can instead be a signed list with cancellations. Computing a train from that list, producing a rank witness when a cap fails, and reconstructing a Gaussian under restricted queries each require their own arguments.

The [statement directory](STATEMENTS.md) joins the printed result numbers, stable keys, source and formal scope. The ranges below use the **statement index**, where each number counts occurrences in reading order. They differ from the theorem numbers printed in the PDFs. Each numbered statement appears once. The linked comparisons give the relevant prior statements, fields, input models and costs.

| Decision | Credit |
|---|---|
| Background | We use an established result, algorithm or elementary fact. |
| Derivation | We give a specialization, proof, accounting step or consequence. We assign no independent novelty to this step. |
| Contribution | We claim the precise result in the last column, relative to the named comparisons. The claim includes the stated hypotheses, input and output. |
| Example | We give a witness, separation or boundary for a specified model. The example carries no general algorithmic lower bound beyond its statement. |

## M1 · What does cancellation preserve?

[Paper](affine_cancellation/main.pdf) · [Prior work and proof comparison](../literature/M1-M4-M7.md)

| Statements | Decision | Scope |
|---|---|---|
| 1.1 | Derivation | [Montanaro](https://arxiv.org/abs/1607.08473) gives the circuit polynomial. We derive the additional translation identities for this extraction. Equal path magnitudes alone do not imply them. |
| 1.2–1.3 | Derivation | Boolean degree bounds and coefficient comparison verify a supplied affine map. They give no general search procedure. |
| 1.4 | Contribution | From a supplied affine involution of displacement rank $r$, we remove $2r$ history bits, preserve each normalized endpoint amplitude and recover the translation identities needed to iterate. |
| 1.5–1.6 | Derivation | Averaging on image cosets gives the support inequality and the condition for equality. |
| 1.7 | Derivation | In adapted coordinates the rank-one criterion implements the Hadamard-pair elimination of [Amy and Stinchcombe](https://arxiv.org/abs/2408.02778). |
| 1.8–1.9 | Example | A rank-three move works even when the common cubic radical vanishes. Repetition separates the two permitted first moves at unbounded size. |
| 1.10 | Derivation | Recognition uses the separated structure of those examples. |
| 1.11–1.12 | Contribution | For the specified Gold permutation presentation, we exclude every nonidentity affine first move and give the sharp displacement degree for complete cleanup with the prescribed fixed set. [Gold’s cube map](https://doi.org/10.1109/TIT.1968.1054106) and the permutation-phase construction have prior credit. |
| 1.13–1.14 | Derivation | Iterating the quotient gives the certificate length. The terminal Gauss calculation and conditional prefix sampling use standard operations. |
| 1.15–1.16 | Background | Quadratic character sums and bounds on isotropic or zero subspaces. |
| 1.17 | Derivation | The component-rank criterion supplies the obstruction used for the permutation family. |
| 1.18 | Example | A reversible Boolean computation retains exact counting in the accepting mass despite positive survivors. |
| 1.19 | Contribution | A simultaneous mixed-difference condition is inherited by the quotients. It gives rank-one factorization of every productive affine move and confluence up to phase- and endpoint-preserving affine isomorphism on literal histories. See the [comparison with path rewrites](../literature/M1-chronology.md). |
| 1.20 | Derivation | Translation orthogonality is equivalent to normalization under all linear records. The mixed state follows by the Walsh basis change. |
| 1.21 | Contribution | For a specified unrecorded quotient chain, the rank of the record on its lifted displacement space gives the exact squared error of the retained joint vector. This uses the original normalization. |

## M2A · Where does the additive saving come from?

[Paper](weighted_quadratic/main.pdf) · [Prior work and proof comparison](../literature/M2A-M2B-M3.md)

| Statements | Decision | Scope |
|---|---|---|
| 2A.1–2A.3 | Background | Affine substitution, exact Gauss sums and their support and magnitude after partial summation. |
| 2A.4 | Derivation | Successive quotients by the earlier block images bound compatibility under the parity hypothesis. Conditioning on nonpivots gives the separate full-support estimate. |
| 2A.5 | Contribution | We bound cancellation for independent blocks with the stated spread, disjoint block pivots, within-side phases and a retained affine indicator. A nonuniform block law need not factor over coordinates. |
| 2A.6 | Contribution | [Keil](https://arxiv.org/abs/1308.6680) and [Karam](https://arxiv.org/abs/2207.08030) give the disjoint-minor interpolation step for scalar coordinates. We bound the extra rank needed to restore symmetry inside untouched blocks over the binary field. |
| 2A.7–2A.8 | Derivation | Splitting off touched blocks bounds the cut rank. The explicit syndrome presentation then permits ordinary convolution. |
| 2A.9 | Derivation | The pivot alternatives yield the deterministic additive algorithm with separate spread hypotheses. |
| 2A.10–2A.12 | Contribution | We identify proportional continuation rows on the affine fiber, include their relative phases in the merge and charge exact transitions and bit work. [Kashyap](https://arxiv.org/abs/0705.1384) and [de Colnet et al.](https://arxiv.org/abs/2605.29944) supply the trellis and linear-layout precedents. |
| 2A.13 | Derivation | The absolute mass cannot increase by the triangle inequality. [Gate merging](https://arxiv.org/abs/2202.12114) and [negativity bounds](https://arxiv.org/abs/1503.07525) already exploit cancellation before taking absolute values. |
| 2A.14 | Contribution | We normalize each surviving suffix independently, keep its equations inside the expectation and charge deterministic precision using the absolute mass after the prefix merge. A common pivot order synchronizes the suffix decisions. |
| 2A.15 | Derivation | Substitution of parameter bounds gives the polynomial regime. |
| 2A.16–2A.17 | Derivation | [Trevisan’s disjoint-clause alternative](https://eccc.weizmann.ac.il/report/2002/069/) motivates the packing recurrence. We use direct sums of factor row spaces and track attenuation. The shared exponent also applies to M2B. |
| 2A.18–2A.19 | Derivation | Orthogonal characters identify the exact cut rank. Unfolding rank bounds the dimension of any linear continuation for that cut. |
| 2A.20 | Example | Kashyap supplies the pathwidth hardness. The specified tables make the scalar identically one while preserving the layout problem. |

## M2B · Which certificate does the circuit supply?

[Paper](pauli_contraction/main.pdf) · [Prior work and proof comparison](../literature/M2A-M2B-M3.md)

| Statements | Decision | Scope |
|---|---|---|
| 2B.1 | Derivation | The circuit compiler specializes [Pauli propagation](https://arxiv.org/abs/1901.09070) and [weighted encodings](https://arxiv.org/abs/2403.07197) to one observable with an explicit normalization. |
| 2B.2 | Contribution | We group constraints by the same row space on the current affine fiber and propagate the equalities exposed by intersecting their allowed sets. This identifies the input to the packing certificate. |
| 2B.3–2B.6 | Derivation | Complementary counts, affine slicing, independence and maximal packing supply the two alternatives. |
| 2B.7 | Contribution | A large packing certifies the **whole** expectation is small. Otherwise one conditioning step leaves exact affine evaluations. This exact-or-small conclusion adds information to the shared additive exponent in M2A. |
| 2B.8 | Derivation | A logarithmic absolute-sum bound yields polynomial work. Under the sign promise the small-answer branch is impossible once the tolerance is below the gap. |
| 2B.9–2B.10 | Derivation | Normal factor graph duality of [Forney and Vontobel](https://arxiv.org/abs/1102.0316) and elementary elimination give the transformed bound and radical simplification. |
| 2B.11 | Contribution | We quantify the decrease of the Fourier absolute-sum bound for the specified phase changes. The bound concerns that representation. |
| 2B.12 | Derivation | Completing the nondegenerate quadratic form identifies its dual coupling. |
| 2B.13–2B.16 | Example | A code family compares widths, exact counting and Fourier mass on the same gate lists. [Knill–Laflamme](https://arxiv.org/abs/quant-ph/9909094) and [Shepherd](https://arxiv.org/abs/1005.1744) establish the code connection. [Vyalyi](https://arxiv.org/abs/cs/0304044) supplies the counting result. |
| 2B.17–2B.25 | Derivation | Partial Fourier expansion and quadratic marginalization produce the explicit ranks, normalization changes and support sizes. The general transform identities have prior credit. |
| 2B.26–2B.31 | Derivation | The rotation form, admissibility equations and path formula specialize Clifford and Pauli calculus. They justify the compiler and refinement steps. |

## M3 · Which evaluations enter the certificate?

[Paper](clifford_reconstruction/main.pdf) · [Prior work and proof comparison](../literature/M2A-M2B-M3.md)

| Statements | Decision | Scope |
|---|---|---|
| 3.1 | Contribution | We charge every attempted evaluation of the supplied circuit, including failures, then certify reconstruction from the derivatives and values that survived at their actual precision. |
| 3.2–3.3 | Derivation | Clifford conjugation and rotation folding follow [established compiler techniques](https://arxiv.org/abs/1912.06070). The resulting syntax bounds the bandwidth used here. |
| 3.4 | Contribution | We bound the cost of computing derivatives after combining commuting Pauli rotations. Failed evaluations still count toward the total work. |
| 3.5–3.6 | Derivation | Normalization, Parseval and a dual estimate turn rational reconstruction weights into a certificate. |
| 3.7 | Derivation | Hermite interpolation and [recovery of missing derivatives](https://arxiv.org/abs/1009.2028) have direct precedents. Subtracting the row energies gives the stated sufficient erasure budget for this normalized finite grid. Once a node is missing, the stated sufficient condition also permits value-only recovery on the survivors. |
| 3.8–3.9 | Derivation | The value-only and arbitrary-subset guarantees follow from finite Fourier inversion and Lagrange weight bounds. |
| 3.10–3.12 | Derivation | Grid coverage and bounds on the number of non-Clifford rotations quantify when the evaluator suffices. |
| 3.13 | Background | Phase-aware Clifford amplitude computation uses binary stabilizer operations. |
| 3.14 | Derivation | The feasible interval follows by optimizing a linear functional over the stated finite-grid constraints. |

## M4 · Can we find the structure from the constraints?

[Paper](quadratic_compatibility/main.pdf) · [Prior work and proof comparison](../literature/M1-M4-M7.md)

| Statements | Decision | Scope |
|---|---|---|
| 4.1 | Background | Exact evaluation of binary quadratic character sums. |
| 4.2 | Example | Independent sets give a direct counting example with rank-two individual tests. |
| 4.3–4.5 | Derivation | Affine elimination, radical restriction, slicing and character expansion account for all branches and normalizations. |
| 4.6 | Derivation | The star or top classification gives a reduction to at most four Gaussian calls. |
| 4.7 | Background | [Ghorpade, Patil and Pillai](https://arxiv.org/abs/0710.5161) classify decomposable subspaces. In degree two they lie in a star or the exterior square of a three-dimensional space. |
| 4.8 | Derivation | Restricting to the kernel of a fixed covector computes the intersection with its star. |
| 4.9 | Contribution | From a basis of an arbitrary span, we find a core of codimension at most $c$ in $2^{c+O(1)}\mathrm{poly}(N)$ work. A probe exposes a row plane. Two simultaneous membership equations detect whether the plane extends to a full top. |
| 4.10–4.11 | Derivation | At most two selector bits produce affine cells. Standard auxiliary variables replace explicit cubic products. |
| 4.12 | Background | [De Colnet et al., Lemma 3(iv)](https://arxiv.org/pdf/2605.29944v2#page=21), and [Geerts et al., Proposition 7.1](https://arxiv.org/pdf/2610.00547v1#page=35), cover marginalization on affine support with free variables. |
| 4.13–4.15 | Contribution | A core and its complement give a pointwise expansion with at most $4\cdot 2^c$ terms before any optional supplied slice. We preserve the original boundary variables and charge for discovering the core. |
| 4.16–4.18 | Derivation | A supplied cover, Gaussian query operations and quadratic-fiber magnitudes give the ingredients of the output law. |
| 4.19 | Contribution | We construct an output distribution from the polarization map and its constant-polarization slices, separating search and setup from the cost of each probability query. |
| 4.20–4.22 | Derivation | Specialization to affine cells, exact conditional masses and prefix sampling use the compiled law. |
| 4.23 | Derivation | The binary-tree denominator argument is classical. The slice ranks identify the smallest positive mass and the minimum worst-case number of random bits for this raw law. |
| 4.24–4.25 | Derivation | The constrained quotient retains its equations. The approximation step invokes Viola’s generator under the specified degree and normalization assumptions. |
| 4.26–4.27 | Example | The rank and mixed-exponent examples concern specified coordinate and dualization choices, including the Gold family. |
| 4.28 | Derivation | We verify the supplied field transport data and use them to evaluate the transformed expression. |
| 4.29 | Derivation | Restrict the quadratic character sum to shifts that preserve the label. Averaging the surviving fractions on active slices gives exact total variation. |
| 4.30 | Contribution | The compiled quadratic sums test a supplied register and find a distinguishing event with exact squared gap. At constant active polarization they also recover the entire subspace of invisible rows. |
| 4.31 | Contribution | For a designated menu the optimum is NP-hard even with an easy terminal law and a common one-bit test of gap at least 1/16. The reduction uses Independent Set and the [Alon–Goldreich–Håstad–Peralta construction](https://johanhastad.se/almostindep.pdf). |

## M5 · Can the simulation construct its own representation?

[Paper](gaussian_tensor_trains/main.pdf) · [Prior work and proof comparison](../literature/M5-M6.md)

| Statements | Decision | Scope |
|---|---|---|
| 5.1–5.3 | Background | Gaussian elimination on affine support, bilinear expansion of overlaps and the Gram projection formula. |
| 5.4 | Derivation | Support recovery and quadratic interpolation specialize the binary stabilizer representation of [Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0304125). An exact residual check verifies equality. |
| 5.5–5.6 | Derivation | Gate updates and repeated tests detect exact returns to one quadratic phase on an affine support. |
| 5.7–5.8 | Contribution | We locate pivots from succinct signed sums despite cancellation, returning an explicit rejection minor or exact train cores. For tensor cross interpolation and its error analysis see [Savostyanov](https://arxiv.org/abs/1305.1818) and [Qin et al.](https://arxiv.org/abs/2207.04327). |
| 5.9 | Background | Contraction queries and exact changes of train coordinates. |
| 5.10 | Contribution | We reconstruct from the specified point, prefix-mass, parity and Pauli queries. With the full cores, [Leone et al.](https://arxiv.org/abs/2106.12587) and [Haug–Piroli](https://arxiv.org/abs/2207.13076) already imply decision, and the Pauli representation of [Tarabunga et al.](https://arxiv.org/abs/2401.16498) supports direct reconstruction. |
| 5.11 | Derivation | Generator expectation bounds give the supplied approximate-stabilizer certificate, as in [Kalev, Kyrillidis and Linke](https://arxiv.org/abs/1808.10786). |
| 5.12–5.13 | Contribution | We evaluate prefix sums of the residual score on implicit columns, choose actual columns deterministically and charge the required contractions. [Farahat, Ghodsi and Kamel, Eq. (17)](https://proceedings.mlr.press/v15/farahat11a.html), give the score. [Fornace–Lindsey](https://arxiv.org/abs/2407.01698) and [Chen et al.](https://arxiv.org/abs/2207.06503) give the associated selection and trace calculations. |
| 5.14 | Background | Projection-chain loss bounds follow established tensor-train analysis and quantum union bounds. |
| 5.15 | Contribution | We assemble and certify the approximation from the succinct coefficients with explicit bit work. [Shi, Ruth and Townsend](https://arxiv.org/abs/2111.10448) supply the neighboring-basis construction once the spaces are known. |
| 5.16–5.22 | Derivation | Allocating accuracy and normalizing the state yield the selected-observable, output-law and sampling guarantees. For one static conversion the same bound applies to a common adaptive experiment by the usual measurement-effect argument. The ticket bounds use dyadic arithmetic. |
| 5.23 | Contribution | We verify the exact two-format alternative at every prefix, charge for recognizing switches and detect its first violation. The guarantee applies to that particular cover. |
| 5.24–5.26 | Derivation | Doubling, factorwise compilation and backwards restriction to a conservative observable cone specialize standard strategies. |

## M6 · Can two poor approximants cancel their errors?

[Paper](mixed_representation/main.pdf) · [Prior work and proof comparison](../literature/M5-M6.md)

| Statements | Decision | Scope |
|---|---|---|
| 6.1 | Contribution | We give a family with an easily computed overlap sign for which a coherent sum of stabilizers and one physical train or binary tree requires an exponential budget at fixed Euclidean error below one. The network order or tree can depend on the state. |
| 6.2 | Contribution | The projection formula is already in [Bloch and Karp, Lemma 4.11](https://arxiv.org/pdf/2109.04558v3#page=27). Combining its sparse supports with a per-fiber dictionary budget gives the distance inequality even when the summands have unbounded norms. |
| 6.3 | Derivation | The observable is [Forrelation](https://arxiv.org/abs/1411.5729). The four control cases give a formula whose sign is the phase at the supplied point. |
| 6.4 | Contribution | The same restrictions preserve CCZ copies and a matching across the physical cut. The resulting product bound uses the CCZ estimate valid at every length in the preprint by [Labib and Russo, Theorem 1](https://arxiv.org/pdf/2612.22763v1#page=2). That estimate is an external mathematical dependency. |
| 6.5 | Contribution | Under the graph-pair promise with unknown dual bases, the left coefficients and the right constant determine the sign in polynomial time. The [comparison](../literature/M6-readout.md) separates this input restriction from general tensor decomposition and full layout recovery. |
| 6.6 | Derivation | Combine Proposition 3 and Theorem 5 with a [small-bias set](https://doi.org/10.1002/rsa.3240030308) and exact quadratic sums. The approximation guarantee follows from Parseval. The elementary cutoff is an optional shortcut. |
| 6.7 | Derivation | Apply the cut bound to every syndrome after fixing the auxiliary registers. Entropy subadditivity gives a constant average error on local tests. The measurement settings use [Zhu and Hayashi](https://doi.org/10.1103/PhysRevApplied.12.054047). See the [comparison with low-energy bounds](../literature/M5-M6.md#local-measurements-and-replacement-states). |

## M7 · Why do the quadratic terms matter?

[Paper](hidden_layout/main.pdf) · [Prior work and proof comparison](../literature/M1-M4-M7.md)

| Statements | Decision | Scope |
|---|---|---|
| 7.1 | Contribution | With zero radicals, we reduce paired binary layout recognition to Boolean compatibility and reconstruct dual bases. The system tests the lower-degree terms left invisible by polarization. |
| 7.2 | Derivation | The block-preservation argument connects the two primitive decompositions. [Belitskii and Sergeichuk](https://arxiv.org/abs/0710.0834) establish single-form uniqueness over arbitrary fields. |
| 7.3 | Contribution | We reduce efficient edge domination to exact recognition with disjoint volume triples and reversal quadratics. [Cardoso et al.](https://doi.org/10.1016/j.dam.2008.01.021) supply the source hardness. |
| 7.4 | Derivation | The reduction’s overlap bound excludes its nonempty yes-instances from the promised sign problem. |
| 7.5 | Derivation | Branching on free columns and [treewidth algorithms](https://arxiv.org/abs/1304.6321) on the constructed constraints give the stated componentwise running time. |
| 7.6 | Contribution | Under the path promise, the left coefficients, width and right constant suffice for the exact signed overlap in unknown dual bases. The distinctive step is recovering the needed shift from restricted quadratic sums. We use standard Walsh transforms, centroid decomposition and finite-state counting. |

## Scope of the credit decisions

These decisions describe the mathematical contribution relative to the sources in the [detailed comparisons](../literature/README.md). We make no claim of first public disclosure. A preprint’s submission date, the date of a particular theorem version, and the date of this collection are separate facts. We distinguish theoretical work bounds from measured speedups, and a result on a representation from a result on all simulators.
