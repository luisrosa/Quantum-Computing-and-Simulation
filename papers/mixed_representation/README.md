# Approximating cubic phase states by sums of stabilizers and tensor networks

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Review questions](REVIEW.md) · [Numerical checks](check_complex.py)

Suppose a short stabilizer sum and a small tensor network both fail to approximate a state. Could their sum still work? The two terms can have arbitrarily large norms and nearly cancel. Theorem 1 gives a family for which at least one budget must grow exponentially at fixed Euclidean error below one. The sign of the specified overlap is easy given the graph and shift.

| Question | Where to look |
|---|---|
| What counts as a network here? | Sections 1–2 distinguish a sum of vectors from a network written in another basis. |
| How do I control cancellation? | Lemma 2 bounds the number of dictionary terms surviving a contraction. |
| Why is the overlap large? | Proposition 3 proves the identity for the two polynomials and evaluates the graph-dependent factor. |
| Which result do I use from the literature? | Section 5 applies the all-length CCZ estimate in [Labib and Russo, Theorem 1](https://arxiv.org/html/2612.22763v1). |
| Can I choose the tree after seeing the state? | Section 6 permits that choice. Section 7 explains why independent orders for two trains are a separate question. |

## Rebuild and check

With TeX Live installed, run the following in this directory. The source includes the bibliography. The PDF is written to **build/main.pdf**.

~~~sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build main.tex || exit 1
done
~~~

For the optional finite checks use Python 3.10 or newer with NumPy installed and assertions enabled.

~~~sh
python3 check_complex.py
~~~

The checks compare complex cofactor contractions against a coordinate dictionary and test the bias identity on small graphs. They do not verify the external stabilizer-rank bound.
