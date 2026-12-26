# M6 · What can one phase reveal about a pair?

[Manuscript](../papers/mixed_representation/main.pdf) · [Theorem 5](../papers/mixed_representation/readout.tex) · [Centroid argument](../papers/mixed_representation/alternatives.tex) · [Other M6 claims](M5-M6.md) · [Tests](../research/cubic_walsh/check_readout.py)

## Claim assessed

The input is a **promised** graph pair from M6 after an unknown simultaneous dual linear change of coordinates. Independent additive constants are allowed. The one-sided algorithm receives the width, the left squarefree coefficient list and the right constant bit. It computes the exact sign deterministically in polynomial bit work. The right constant is necessary with these conventions. Flipping that bit alone reverses the answer while preserving the left polynomial.

The graph family gives a rank gap for contractions of the third difference. Two successive radical calculations and an affine system then recover the sign without identifying a graph, a complete decomposition or the full shift. Appendix B extends the method to cubics constant on cosets of their third-difference radical, with even register width at least four. The two-sided method uses the annihilator of a right summand. The one-sided method lifts a left summand and tests ranks there. The contribution concerns the information sufficient for this sign. The decomposition and radical computations use established linear algebra.

## Comparison with public results

| Prior result | Inputs and guarantee | What the comparison leaves to prove |
|---|---|---|
| [Aaronson and Ambainis, 2014 preprint, §§1 and 6](https://arxiv.org/pdf/1411.5729) | Introduces Forrelation and studies oracle complexity and explicit multi-function problems. | An explicit pair with a shared construction can encode strong correlations absent from a generic oracle promise. In M6, even value access to a degree-three Boolean phase suffices to infer its coefficients by evaluating it on supports of size at most three. Access to a single structured pair does not resolve the generic query problem. |
| [Bravyi, Gosset, Grier and Schaeffer, Theorem 5, p. 6](https://arxiv.org/pdf/2102.06963#page=6) | Gives a randomized additive estimator for graph-based Forrelation with local factors and a partition of bounded induced treewidth. | The M6 graph indexes the cubic terms. Each controlled edge and each member of a five-bit group contributes a three-variable phase. After an unknown basis change the list can be dense. One must explain how its sign can be read without either a graph partition or the nonconstant right coefficients. |
| [Buzet and Chailloux, public preprint, 2026](https://arxiv.org/pdf/2604.15248) | Studies IQP algorithms for oracle 2-Forrelation, including oracle separations. | Changing the quantum query model gives no identification of the hidden rank functional for the promised ANF. The M6 procedure depends on the exact algebraic coupling of the two inputs. |
| [Belitskii and Sergeichuk, Theorem 9](https://arxiv.org/pdf/0710.0834#page=9) and [Huang, Lu, Ye and Zhang, Theorem 1.2](https://arxiv.org/pdf/2110.07915#page=2) | Direct-sum uniqueness for multilinear forms and a center-based construction. The latter paper's standing characteristic hypothesis at the end of its introduction excludes binary cubics. | These supply the mathematical setting of the second proof. We give the binary idempotent algorithm explicitly and separately show how to select the useful summand and lift it through a radical. Neither a unique direct sum nor a choice of basis in it specifies the lower-degree shift. |
| [Canino, Flavi and Jelisiejew, public preprint, Theorem 1.7 and §2.1](https://arxiv.org/pdf/2512.05215#page=3) | A concise tensor decomposes into its finest summands through the centroid. The paper works over an algebraically closed field and distinguishes ordinary tensors from symmetric powers. | M6 works on alternating **third differences** over the binary base field. It avoids identifying a Boolean polynomial with a symmetric tensor via division by a factorial. Commutativity makes the idempotent equation binary-linear in the centroid. The one-sided method bypasses this calculation altogether. |
| [Fang, Huang and Liao, Theorem 1.2, 2025](https://arxiv.org/pdf/2503.01205#page=2) | Studies simultaneous decompositions for polynomials on a common variable set using the Jordan algebra of their center. | M6 has a dual pairing and seeks a single sign. The decomposition needed in the alternative method can be done separately on two quotients. The ordinary Jordan product involving division by two cannot be invoked over the binary field. |

## The difference from complete recognition

[M7](../papers/hidden_layout/main.pdf) asks whether a simultaneous dual layout exists, allowing all signs and gaps. Its constructive equivalence assumes both third differences have zero radical. Under M6's promise the graph can contain isolated vertices, and the extra bit for even width sometimes remains unused. The M6 readout identifies the *effect* of these positions without enumerating possible lifts. M7's output is stronger on inputs where it applies. Its hardness argument for exact recognition does not classify this promised sign problem.

Two separate checks are important.

1. A direction in the hidden hyperplane $h=0$ makes the control term of the contraction have rank at most two. The five-bit groups lose at least $m$ ranks collectively. The inequality $m\ge3$ gives the strict gap. For other cubics the threshold can fail, even when the second proof based on primitive summands works.
2. In the radical of the cubic restricted to the hyperplane, a vector can have a component $z$ on the unused part of the $a$ register and an arbitrary $b$ component $t$. The quadratic term $z\cdot t$ can be one. An unused bit in the cubic carries information in the quadratic part. Taking the radical of that quadratic polar removes exactly the offending directions. Omitting this step would require solving the wrong affine equations.

The sign calculation is invariant under dual changes of coordinates. State complexity in a fixed physical basis is a separate matter. A simultaneous permutation preserves the all-orders and all-trees lower bound. General linear mixtures can change physical cut ranks. The proof supplies no new obstruction in that larger model.

## Search record and strength of conclusion

Checked 25 December 2026. Searches included the manuscript title and author, graph-based and cubic Forrelation, structured Walsh overlaps, one-sided sign evaluation, simultaneous polynomial decompositions, multilinear centers, characteristic-two centroid decompositions, and rank tests for hidden hyperplanes of alternating trilinear forms. We compared problem definitions and relevant statements in the linked papers. The [preprint chronology](PREPRINTS.md) separately records first posting dates.

Among the sources reviewed, we found no result giving the same **one-sided input**, graph-pair promise and exact sign output. A more general result would imply this claim only if it also explained how to dispense with the nonconstant right coefficients and the unknown coordinates.

## Estimating the value

[Corollary 6](../papers/mixed_representation/estimate.tex) combines the recovered space with existing small-bias methods. [Alon, Goldreich, Håstad and Peralta, Construction 3 and Proposition 3](https://johanhastad.se/almostindep.pdf) give the finite-field directions. [Viola, proof of Lemma 3](https://www.cs.columbia.edu/~viola/papers/d.pdf#page=3) uses the squared Fourier weights to control an average over shifts in an inductive proof. In our application the remaining polynomial after taking a difference has degree at most two. Hence every inner sum can be evaluated exactly. We need a single small-bias direction, averaged over all its seeds. We assign no independent novelty to the sampling construction or the Parseval estimate.

The relationship between the two polynomials is essential. It gives a squared bias of one cubic in place of a general normalized Forrelation instance. The estimator applies to a dense hidden graph just as it does to a sparse one. At modest accuracy a width bound may already make the correction negligible.

## Reproduction

Run from the repository root with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B research/cubic_walsh/check_readout.py
~~~

All three routes are tested on 24 graph pairs of widths 37 to 61 under seeded dual shears. The tests recover the subspaces $A$ and $B_0$ and compare the output against Proposition 3. Eight cases have padding, eight have isolated vertices, and six include a right constant flip. The last comparison is different. It forms the entire Walsh sum for 28 small pairs whose polynomial $P$ consists of disjoint triples. Both centroid routes apply to all 28. The four width-17 pairs also have the global contraction-rank gap for the direct route. No small Walsh check is used as evidence for the asymptotic state lower bound.

The same command also covers 961 additional full transforms on width-nine inputs with varying radicals and checks both estimator branches against the exact three-vertex edgeless formula.
