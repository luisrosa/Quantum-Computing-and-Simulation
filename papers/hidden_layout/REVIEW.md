# Independent review questions for hidden rectangular layouts

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Manuscript](main.pdf) · [Reproduction](README.md) · [Primary sources](switch_bib.tex)

Two claims deserve separate review. Theorem 3.1 characterizes the layouts when both radicals vanish. Theorem 6.1 proves NP-completeness of existence without an overlap promise. Neither theorem decides the sign of the overlap.

## What has already been done?

[Huang, Lu, Ye and Zhang, Theorem 1.2](https://doi.org/10.1016/j.laa.2023.05.012) identify primitive summands using the center in a characteristic regime excluding the binary case. [Belitskii and Sergeichuk, Theorem 9(b)](https://arxiv.org/pdf/0710.0834#page=9) give uniqueness over arbitrary fields. [Fang, Huang and Liao, Theorem 1.2](https://arxiv.org/pdf/2503.01205) treat several polynomials in the same variables. Their Jordan product uses one half. Here the changes on the two sides are dual, mixed terms of prescribed kinds are allowed and the ground field has characteristic two.

[Bei et al., Theorem 3 and Corollary 4](https://arxiv.org/pdf/1904.03950) already obtain hardness for isotropic three-decomposition. The candidate contribution here is the exact paired problem with lower-degree exclusions, even when both trilinear parts are given as disjoint triples. A comparison should account for the reduction in both directions, including the quadratic terms.

## Review the equivalence before the reduction

1. Verify that primitive centroid idempotents are computed over the binary field. The nullity of the later integer constraints is computed over the rationals. Replacing either field changes the argument.
2. Check why a selected projection on one side must preserve every primitive block on the other. The proof uses a derivation identity. Pairwise commutation of all primitive projections would be a stronger assumption.
3. On a candidate satisfying the cubic tests, check that the mixed second difference between the long and switch spaces is bilinear. The spanning-list test relies on the prior cubic constraints.
4. Check sufficiency by assembling dual bases from the three images. Empty registers are permitted. The widths are free, so disconnected constraint components can be solved independently.

## Review the reduction

[Cardoso et al., Theorem 4.2](https://doi.org/10.1016/j.dam.2008.01.021) supplies hardness of efficient edge domination for simple 3-regular graphs. The construction here assigns outgoing and incoming triple products to the two phases. The reversal coupling on each edge belongs only to the first polynomial.

- The integer constraints count selected neighbors with multiplicity. Verify the coefficients of both adjacency equations.
- Check both orientations of the forbidden quadratic term. If a vertex selects the first long block and misses the second, all three neighbors must select the first, contradicting the second equation.
- At a vertex with equal labels, verify that all its neighbors also have equal labels. What would the first adjacency equation give at a vertex with unequal labels? Once the selections coincide, the ones are independent and the zeros induce a matching. Check the converse before invoking hardness.
- For the graph in Figure 1, check the displayed selections before adding the reversal terms. Then multiply the printed integer vector by the stated matrix. The certificate must rule out *all* common selections, including ones unrelated to those drawn.

## Keep the promise separate

The normalized Fourier norm of a triple sign is 5/2. The product estimate bounds the overlap magnitude by $(5/(4\sqrt 2))^N$ for a graph on $N$ vertices. A nonempty positive instance has at least ten vertices, so its overlap is below one third. The construction gives no hardness result for large-overlap recognition or for computing a signed observable.

A priority check should look for a paired decomposition theorem over characteristic two that also tests the quadratic exclusions. A test depending only on the two trilinear forms would give the same verdict for the two inputs in Figure 1.
