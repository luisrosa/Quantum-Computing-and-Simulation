# Structured contraction of Clifford+T circuit expectations

[All eight papers](../README.md) · [Priority review](../../literature/M2A-M2B-M3.md) · [Formal scope](../../formal/STATEMENTS.md)

L. F. Rosario Freytes · Research draft

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Questions for reviewers](REVIEW.md)

What do I have to keep if I only want one Pauli expectation? Two paths can differ in which rotations split and agree on how many did. Two constraints on the same pair of bits can each allow three values but force an equality when taken together. Figure 1 shows what disappears if I take their affine hulls separately.

## Reading the paper

| Question | Where to look |
|---|---|
| Where do the signs and coefficients come from? | Theorem 2.1 gives the expansion. Appendix D keeps the Pauli product in gate order. |
| When can I sum exactly? | Theorem 3.5 counts the linear forms fixed before quadratic summation. |
| When does an additive tolerance help? | Theorem 3.8 uses the absolute bound after grouping. Its exponent depends on the circuit representation and the requested accuracy. |
| What changes in Fourier coordinates? | Corollary 4.1 and Theorem 4.3 include the absolute mass of the transformed tables. Appendix C supplies the estimates. |
| When can those bounds mislead me? | Section 5 compares an even-parity code and a circuit that cancels to the identity. |
| What if I transform only some arguments? | Appendices A and B track the size, constraints and normalization of the transformed sum. |

The input is a Clifford+T gate list, a computational basis input and a signed Hermitian Pauli output. The paper bounds the cost for the representation it constructs. An equivalent circuit or a different expansion can have different costs. The examples compare representations of a selected scalar. They establish no general advantage over other simulators.

## Reproducing the draft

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

In this repository, the existing weighted-sum tests cover the signed-axis implementation.

```sh
python3 -m unittest discover -s tests/weighted_quadratic -v
```

The Python routines start from signed Pauli axes. The elementary-gate conversion and the general partial transforms are mathematical results outside the implemented interface. Small direct comparisons check software behavior on those inputs. They leave the general proofs for review.
