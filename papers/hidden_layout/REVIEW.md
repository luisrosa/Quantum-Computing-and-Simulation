# Recognizing compatible block decompositions of Boolean cubics in dual bases

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Reproduction](README.md) · [Primary sources](switch_bib.tex)

Theorem 3.1 characterizes the layouts when both radicals vanish. Theorem 6.1 proves NP-completeness of existence without an overlap promise. Neither theorem decides the sign of the overlap.

## Attribution

[Huang, Lu, Ye and Zhang, Theorem 1.2](https://doi.org/10.1016/j.laa.2023.05.012) identify primitive summands using the center in a characteristic regime excluding the binary case. [Belitskii and Sergeichuk, Theorem 9(b)](https://arxiv.org/pdf/0710.0834#page=9) give uniqueness over arbitrary fields. [Fang, Huang and Liao, Theorem 1.2](https://arxiv.org/pdf/2503.01205) treat several polynomials in the same variables. Their Jordan product uses one half. [Canino, Flavi and Jelisiejew, Theorem 1.7 and §2.1](https://arxiv.org/pdf/2512.05215v1#page=3) give the centroid decomposition for concise tensors over an algebraically closed field. We use the direct-sum principle over the binary base field, solving for binary idempotents. Here the changes on the two sides are dual, mixed terms of prescribed kinds are allowed and the ground field has characteristic two.

[Bei et al., Theorem 3 and Corollary 4](https://arxiv.org/pdf/1904.03950) already obtain hardness for isotropic three-decomposition. Our contribution in Theorem 6.1 is the exact paired problem with lower-degree exclusions, even when both trilinear parts are given as disjoint triples. Theorem 3.1 supplies the paired criterion used in that reduction.

## Why the equivalence holds

1. We compute primitive centroid idempotents over the binary field and the nullity of the integer constraints over the rationals. The first step uses binary-linear squaring, the second keeps actual slot counts.
2. A derivation identity makes each selected projection preserve every primitive block on the opposite side. Individual primitive projections on opposite sides need not commute.
3. Once the cubic constraints hold, the mixed second difference between registers $a,h$ and likewise $d,i$ is bilinear. Evaluating it on spanning lists excludes precisely the forbidden quadratic couplings.
4. The three projection images yield bases whose dual bases give the opposite registers. Widths are free and may be zero, so the connected components of the original constraint graph can be solved independently.

## Why the reversal terms matter

[Cardoso et al., Theorem 4.2](https://doi.org/10.1016/j.dam.2008.01.021) supplies hardness of efficient edge domination for simple 3-regular graphs. The construction here assigns outgoing and incoming triple products to the two phases. The reversal coupling on each edge belongs only to the first polynomial.

The integer equations alone describe efficient edge domination on the bipartite double cover of the input graph. The reversal clauses force the two selections to agree. A selected left block with an unselected right block would force three selected left neighbors, contradicting the second equation. This gives coordinatewise order. A vertex with equal labels can then have only equally labelled neighbors, so a strict inequality would force three selected right neighbors, contradicting the first equation. Once the selections agree, the ones are independent and the zeros induce a matching covering all zeros. Such a partition gives a layout by assigning the three allowed arc types to the three registers.

Figure 1 separates the two inputs with identical third differences. Without reversal terms the displayed selections work. With them, multiplying by the printed vector would give $4z_1+z_{12}=2$, impossible for bits. This rules out all common selections.

## Keep the promise separate

The normalized Fourier norm of a triple sign is 5/2. The product estimate bounds the overlap magnitude by $(5/(4\sqrt 2))^N$ for a graph on $N$ vertices. A nonempty positive instance has at least ten vertices, so its overlap is below one third. The construction gives no hardness result for large-overlap recognition or for computing a signed observable.
