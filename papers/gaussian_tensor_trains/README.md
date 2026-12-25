# Constructive conversion of Gaussian sums into tensor trains

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Review questions](REVIEW.md) · [Bibliography](references.tex)

Suppose I can look up any entry of a rank-one matrix. How do I find a nonzero entry if there is only one? Here the input is a list of weighted quadratic signs on affine supports. I can ask for the squared mass of a whole block, including cancellation between terms. That lets me find a pivot without scanning the matrix.

## Where to start

| Question | Location |
|---|---|
| What information do I get from the Gaussian list? | [Section 2](sections/01_model_and_queries.tex) specifies the exact real field and the cost of mass and overlap queries. |
| Can the whole sum be one Gaussian? | [Section 3](sections/02_recognition.tex) gives an exact test. |
| Can I meet the rank cap in the given bit order? | [Section 4](sections/03_exact_tensor_trains.tex) constructs a train or exhibits a nonsingular minor. |
| What if I can tolerate error? | [Section 5](sections/04_collective_approximation.tex) selects columns of the original unfoldings and builds the cores from overlaps. A failed search with a reduced budget leaves the best error open. |
| How do I use the train? | [Section 6](sections/05_physical_readout.tex) distinguishes estimating an expectation from sampling a normalized distribution. |
| Can I change representations during a circuit? | [Section 7](sections/06_exact_hybrid.tex) uses exact conversions. [Section 8](sections/07_implementation_scope.tex) explains why an approximation guarantee on one state need not persist. |

At each cut the approximation theorem assumes that some rank-r approximation has squared error at most half the allocated tolerance. The selected space can have dimension larger than r. The theorem charges the numerical ranks, the entire input length and the tolerance bit lengths. The order is fixed throughout.

## Rebuild the PDF

Keep this directory at **papers/gaussian_tensor_trains**. From the directory containing **papers**, run the following with TeX Live installed. Only files in this manuscript directory are read as mathematical sources.

~~~sh
mkdir -p build/gaussian_tensor_trains
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build/gaussian_tensor_trains \
    papers/gaussian_tensor_trains/main.tex || exit 1
done
~~~

The result is written to **build/gaussian_tensor_trains/main.pdf**.
