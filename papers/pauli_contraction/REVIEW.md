# Clifford+T contraction · Attribution and proof guide

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

[Structured contraction of Clifford+T circuit expectations](main.pdf) · [Source](main.tex)

**Theorems 3.2, 3.5 and 3.8** explain how one set of observations does two jobs. We identify equal row spaces on the current affine fiber, intersect the allowed path constraints before taking their hulls, and extract the common attenuation from complementary split indicators. One direct-sum selection then certifies a small expectation or reduces the entire remaining calculation to exact quadratic sums.

## Attribution by step

| Step | Attribution |
|---|---|
| Signed paths | [Rall et al.](https://doi.org/10.1103/PhysRevA.99.062337) develop Pauli propagation and [Mei et al.](https://arxiv.org/abs/2403.07197) encode circuit simulation by weighted counting. Theorem 2.1 specializes this machinery to explicit ordered binary data. |
| Grouping | [Rudolph et al., Figure 5](https://arxiv.org/html/2505.21606v2) merge paths at a common Pauli string. [Karakashian et al.](https://cdn.aaai.org/ojs/7535/7535-13-11065-1-2-20201228.pdf) study relational consistency. Here we detect common observation spaces after affine substitution and recompute the groups whenever the dimension drops. |
| Packing | [Trevisan](https://eccc.weizmann.ac.il/report/2002/069/) gives the disjoint-clause principle. The [weighted-sum paper, Section 7](../weighted_quadratic/main.pdf) already yields the additive exponent for observation rank two and gap $1/4$. The stronger conclusion here is exact summation after one conditioning step whenever the small-value test fails. |
| Fourier bounds | [Forney and Vontobel](https://arxiv.org/abs/1102.0316) supply normal factor graph duality. Corollary 4.1 and Theorem 4.3 specialize it with explicit Gauss and table masses, a normalized atom bound and a quantitative gain per rank increase. |
| Codes | [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9909094), [Shepherd](https://arxiv.org/abs/1005.1744), [Forney](https://doi.org/10.1109/TIT.2011.2104994) and [Vyalyi](https://arxiv.org/abs/cs/0304044) give the enumerator, circuit, duality and counting background. Section 5 realizes the normalized value at $1/\sqrt2$ with zero deficit and compares costs on the same circuit. |

## Why the output is stronger than a generic approximation

Every unbalanced weight depends on one bit. Every unresolved relation excludes one point of a binary plane. A maximal direct sum contains the weight directions and meets every such plane. Fixing its basis makes each weight constant and leaves at most a line in each plane. Every nonempty subset of a binary line is affine. This is why a single round of conditioning suffices.

With $p=2$ and the promise $|E|\ge1/3$, the small-value certificate is impossible and the algorithm gives the exact answer. The cost still depends on $e$. The counting reduction uses several exact values. The identity example only limits phase redistribution at fixed magnitudes, scalar and summation space. Removing adjacent inverse gates solves it immediately.

The commuting-measurement calculation following Corollary 3.9 uses ordinary Walsh inversion and Parseval's identity. Its error estimate applies to a single joint measurement, with a separate invocation of Theorem 3.8 for every nonempty product. The signed-axis implementation evaluates single expectations.

## Distinguishing three ways constraints can change a sum

| Location | Check | Consequence |
|---|---|---|
| Theorem 2.1 and Figure 1 | Two admissibility tests exclude different points of the same plane. | Their intersection forces $u=0$. The deficit falls from two to zero for the $X,Y,X$ circuit. |
| Corollary A.4 | With phase $2y_2$ and table $g(y_1)=(1,2)$, the restriction of the Fourier map to the radical has trivial kernel. Its image misses the required twist. | The affine system is empty and the sum is zero. A zero-dimensional nonempty space would have one word. |
| Theorem B.2 | For $g(y)=(-1)^y$ and constant phase, Fourier support requires $\xi=1$ while marginalization requires $\xi=0$. | Test both support and compatibility. The codimension $h$ in Theorem B.2 counts only the support equations. |

The [full transform test](../../tests/weighted_quadratic/test_algorithms.py) checks the empty system in Corollary A.4. The paper derives the local Pauli conjugation formulas in Appendix D. The formal path theorem accumulates the supplied branch weights and establishes the affine commutation bits.
