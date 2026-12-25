# Recognizing hidden rectangular layouts of binary cubic pairs

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Review questions](REVIEW.md) · [Bibliography](switch_bib.tex)

Suppose I have a cubic on a binary vector space and another on its dual. Can I choose paired bases in which both lists of monomials have the required form?

| Question | Where to look |
|---|---|
| Which mixed terms are allowed? | [Section 1](main.tex) gives the definition. The three register widths are free. |
| How does this differ from decomposing each form separately? | [Section 2](switch_review.tex) compares center methods, simultaneous direct sums and isotropy. |
| What can I recover if both radicals vanish? | [Sections 3–5](recognition.tex) give the constraints and reconstruct the bases. |
| What can change if I delete just the quadratic terms? | [Section 6](switch_hardness.tex) gives a 20-vertex example. The vector printed after Figure 1 certifies that no choice works when those terms are present. |
| What is NP-complete? | Theorem 6.1 concerns layout recognition with no promise on the overlap. Corollary 6.2 explains why the same reduction misses the large-overlap case. |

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
