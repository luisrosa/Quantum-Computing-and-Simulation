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

## What a single polynomial determines

[Theorem 7.1](path_readout.tex) gives an exact signed overlap on the promised path pair, with either sign and magnitude at least $3/8$. The inputs are the width, the left polynomial and the right constant. We allow an arbitrary linear change on the left with its inverse transpose on the right. The [eight-bit comparison](../../tests/examples/check_m7.py) changes only lower terms on the right. The unique split, both cubic parts and the supplied inputs stay fixed, yet the overlaps are $11/16$ and $-9/16$. Only the first pair satisfies the full path promise. A quadratic sum on each control coset recovers the missing shift. Four counts determine the magnitude. [Appendix A](path_example.tex) proves the structural and collision identities.

The [implementation](../../research/cubic_walsh/path_readout.py) returns an exact rational number. Its input omits the graph, shift and all nonconstant right terms. It cannot certify the pair promise. Compare [M6](../mixed_representation/readout.tex), which recovers just enough of a different shift to evaluate the sign.

From the repository root, test the path and the reversal example independently.

~~~sh
python3 research/cubic_walsh/check_switch.py
python3 research/cubic_walsh/check_path_readout.py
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
