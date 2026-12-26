# Structured contraction of Clifford+T circuit expectations

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Attribution and proof guide](REVIEW.md)

Two constraints on $(u,v)$ each allow three points of a binary plane. One excludes $11$, the other excludes $10$. Together they force $u=0$. We use this observation to simplify a path expansion for one Pauli expectation. Theorem 3.8 either certifies $|E|\le2^{-p}$ or gives the exact answer in $2^{O(e+p)}$ times polynomial bit work. The deficit $e$ is computed from the circuit representation.

Section 2 makes the effect concrete on one qubit. Start in $|0\rangle$, rotate by $\pi/4$ about each of $X,Y,X$ in that order, then measure $Y$. Each of two tests removes one point of the same plane. Grouping leaves a line, drops the deficit from two to zero and gives $E=-(1+1/\sqrt2)/2$. The [test](../../tests/weighted_quadratic/test_prefix_suffix.py) checks the dimensions, attenuation and exact value.

## Reading the argument

| Result | What we establish |
|---|---|
| Theorem 2.1 and Appendix D | The ordered Pauli product fixes the signs, endpoint equation and split indicators. |
| Theorem 3.2 | We intersect constraints on each common row space before taking their affine hull. Figure 1 shows why the order matters. |
| Theorems 3.5 and 3.8 | Independent observations bound the magnitude. If that bound fails to certify a small answer, fixing the selected observations leaves exact quadratic sums. |
| Corollary 4.1 and Theorem 4.3 | We account for both Gauss magnitude and Fourier table masses. Appendix C gives a self-contained proof of the full-support estimate shared with [the weighted-sum paper](../weighted_quadratic/main.pdf). |
| Section 5 | An even-parity code and a circuit that cancels to the identity show how strongly the cost depends on the chosen expansion. |
| Appendices A and B | We track the size, constraints and normalization when only some arguments change under a Fourier transform. |

The theorem starts from an explicit Clifford+T circuit, a computational basis input and a signed Hermitian Pauli output. Rewriting the circuit can change the parameters even when the requested expectation stays fixed.

Section 3 also reconstructs the joint distribution of $k$ commuting Pauli measurements. The $2^k-1$ nonempty products must retain their signs. At precision $p$ the total variation error is at most $\sqrt{2^k-1}\thinspace 2^{-p-1}$. Each product has its own deficit.

The [code comparison](../../tests/examples/check_m2b.py) cross-checks all 682 binary matrices with one to three rows and columns. On the 13-qubit even-parity example the exact answer is $169/512$. The packing calculation uses 64 slices at $p=2$ and the dual expansion needs two terms.

## Checking the Fourier calculation

First solve the radical compatibility equations. Corollary A.4 counts compatible frequencies as $2^{t-a_R}$ only when a solution exists. For the phase $2y_2$ modulo four and the table $g(y_1)=(1,2)$, the homogeneous kernel has dimension zero but no frequency can cancel the sign in $y_2$. The sum vanishes. The [regression test](../../tests/weighted_quadratic/test_algorithms.py) compares direct summation with the full Fourier transform on this example.

## Reproducing the paper

From the repository root, with pdfLaTeX and TikZ installed, run

```sh
python3 papers/build.py pauli_contraction
```

The [source](main.tex) includes only this directory's sections and [bibliography](references.tex). To compile with pdfLaTeX directly, run the following from the repository root.

```sh
mkdir -p build/pauli_contraction
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -output-directory=build/pauli_contraction papers/pauli_contraction/main.tex || exit 1
done
```

The weighted-sum tests cover the signed-axis implementation.

```sh
python3 -m unittest discover -s tests/weighted_quadratic -v
```

The Python routines start from signed Pauli axes. The elementary-gate conversion and the general partial transforms are mathematical results outside the implemented interface. The tests compare small instances against operator propagation and enumeration.
