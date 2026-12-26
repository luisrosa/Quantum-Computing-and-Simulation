# Recognizing compatible block decompositions of Boolean cubics in dual bases

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Results and attribution](REVIEW.md) · [Bibliography](switch_bib.tex)

We classify when a pair of binary cubics can share a prescribed register structure in dual bases. Even for disjoint cubic triples, a matching of quadratic terms can change a yes-instance into a no-instance.

| Result | Where to look |
|---|---|
| Allowed mixed terms and free register widths | [Section 1](main.tex) defines the layout and the paired sum. |
| Earlier decomposition methods | [Section 2](switch_review.tex) separates established center and isotropy results from the simultaneous constraints. |
| Exact reconstruction when both radicals vanish | [Sections 3–5](recognition.tex) derive the integer equations and quadratic exclusions, then recover paired bases. |
| NP-completeness of exact recognition | [Section 6](switch_hardness.tex) reduces efficient edge domination. Figure 1 and its integer certificate show what deleting quadratic terms changes. |
| Limits of the reduction | Corollary 6.2 shows that every nonempty yes-instance produced by the reduction has overlap magnitude below one third. |

## A positive test

The [path example in Appendix A](path_example.tex) has a unique register split with either sign and overlap magnitude at least $3/8$. The overlap calculation uses the given shift and pairings. The split alone does not recover this information. Compare [the one-sided calculation](../mixed_representation/readout.tex) on a different family where only a quotient of the shift is needed.

From the repository root, test the path and the reversal example independently.

~~~sh
python3 research/cubic_walsh/check_switch.py
python3 research/cubic_walsh/check_reversal.py --repo
~~~

## Rebuild the PDF

With TeX Live installed, run the following in this directory. The bibliography and figure are in the source files.

~~~sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build main.tex || exit 1
done
~~~

The result is written to **build/main.pdf**.
