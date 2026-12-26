# M6 · What can one phase reveal about a pair?

[Manuscript](../papers/mixed_representation/main.pdf) · [Theorem 5 and second proof](../papers/mixed_representation/readout.tex) · [Other M6 claims](M5-M6.md) · [Tests](../research/cubic_walsh/check_readout.py)

## Claim assessed

The input is a **promised** graph pair from M6 after an unknown simultaneous dual linear change of coordinates. Independent additive constants are allowed. The one-sided algorithm receives the width, the left squarefree coefficient list and the right constant bit. It computes the exact sign deterministically in polynomial bit work. The right constant is necessary with these conventions. Flipping that bit alone reverses the answer while preserving the left polynomial.

The narrow contribution is an explicit way to determine the sign from this information. The graph family supplies a rank gap in the contractions of the third difference. The procedure then uses two different radicals and a final affine system. It never identifies a graph, a complete layout or the full shift. For a general cubic constant on its third-difference radical with even register width at least four, a left centroid alone suffices. A comparison using both lists finds the probe space by annihilating a right summand. With the same coset invariance of the long polynomial, the left centroid alone also suffices. The rank test can be run on the preimage of its unique switch summand, which removes interference from the long cubic. Polynomial-time sign determination given a recognizable decomposition is a weaker claim. We make no priority claim for tensor decomposition, calculation of binary radicals, or general hidden-layout recognition.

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

1. A direction in the hidden switch hyperplane makes the switch portion of the contraction have rank at most two. The five-bit groups lose at least $m$ ranks collectively. The inequality $m\ge3$ gives the strict gap. For other cubics the threshold can fail, even when the second proof based on primitive summands works.
2. In the radical of the cubic restricted to the hyperplane, a vector can have a component $z$ on the unused part of the long register and an arbitrary $b$ component $t$. The quadratic term $z\cdot t$ can be one. An unused bit in the cubic carries information in the quadratic part. Taking the radical of that quadratic polar removes exactly the offending directions. Omitting this step would require solving the wrong affine equations.

The sign calculation is invariant under dual changes of coordinates. State complexity in a fixed physical basis is a separate matter. A simultaneous permutation preserves the all-orders and all-trees lower bound. General linear mixtures can change physical cut ranks. The proof supplies no new obstruction in that larger model.

## Search record and strength of conclusion

Checked 25 December 2026. Searches included the manuscript title and author, graph-based and cubic Forrelation, structured Walsh overlaps, one-sided sign evaluation, simultaneous polynomial decompositions, multilinear centers, characteristic-two centroid decompositions, and rank tests for hidden hyperplanes of alternating trilinear forms. We compared problem definitions and relevant statements in the linked papers. The [preprint chronology](PREPRINTS.md) separately records first posting dates.

I found no public result in this comparison giving the same **one-sided input**, graph-pair promise, and exact sign output. The elementary ingredients have substantial precedent. This is a scoped comparison, with no inference of universal priority. A closer precedent would have to show how the promised coupling makes the nonconstant right coefficients redundant, or provide a more general result that implies this statement without assuming the missing coordinates.

## Reproduction

Run from the repository root with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B research/cubic_walsh/check_readout.py
~~~

All three routes are tested on 24 graph pairs of widths 37 to 61 under seeded dual shears. The tests recover the long and probe spaces and compare the output against Proposition 3. Eight cases have padding, eight have isolated vertices, and six include a right constant flip. The last comparison is different. It forms the entire Walsh sum for 28 small pairs whose long cubic consists of disjoint triples. Both centroid routes apply to all 28. The four width-17 pairs also have the global contraction-rank gap for the direct route. No small Walsh check is used as evidence for the asymptotic state lower bound.
