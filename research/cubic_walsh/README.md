# Cubic phase checks

Use these small examples with [M6](../../papers/mixed_representation/README.md) and [M7](../../papers/hidden_layout/README.md). From the repository root, after installing [the dependencies](../../requirements.txt), run

```sh
python3 research/cubic_walsh/run_checks.py
python3 research/cubic_walsh/check_reversal.py --repo
python3 research/cubic_walsh/check_readout.py
python3 research/cubic_walsh/check_path_readout.py
python3 research/cubic_walsh/check_bias_square.py
```

The first command runs the mixed approximation, complex frame, switch, graph, dual and isolation checks. Its [reference output](checks.log) includes diagnostics on small related examples. The labels refer to the example being tested. The second command isolates the role of the quadratic constraints in the 20-vertex example. The third tests the [sign calculation](one_sided_readout.py) in scrambled coordinates, including unused variables, and the additive estimator with and without shortcuts. The fourth compares [exact path overlaps](path_readout.py) with full transforms on 40 inputs and separately counts transitions. The fifth tests the [squared-bias estimator](bias_square.py) against exhaustive sums, including signed derivatives and the character biases of the direction set. Both one-sided methods use a promise about the complete pair. The promised sign problem and the full layout problem have different inputs and outputs. Keep Python assertions enabled.

## Local records and a second readout

Run `python3 -B research/cubic_walsh/check_records.py` with NumPy for [M6, Corollary 7](../../papers/mixed_representation/local_measurements.tex). On a three-vertex path with the auxiliary bits fixed it compares five color settings with the exact classical rule at all $2^{20}$ addresses. On smaller complex inputs it checks 1,275 comparisons between local rejection events and the corresponding syndrome marginals. It then checks 64 tagged preparations, including ones with equal local records and different shift distributions. The asymptotic bound uses the proof in the paper.

The [triangle test](../../tests/examples/check_m6.py) exercises a separate implementation decision in Corollary 6. After the leading-term test, the estimator uses a byte table through width 20. It can extend that table through width 24 if the subset transform uses no more additions than the number of quadratic sums. At width 22 and tolerance $1/2000$ this gives the exact answer with a 4 MiB table. The comparison counts operations and makes no timing prediction.

## Independent checks at larger widths

Run the [extended comparison](check_extended_readout.py) from the repository root with NumPy installed.

~~~sh
python3 research/cubic_walsh/check_extended_readout.py
~~~

For M6, the check disables both shortcuts and evaluates the general estimator on complete graphs with three and four vertices. The reference bias follows from the $m+1$ independent sets. For M7, it forms both entire truth tables on 20 bits for each of the 128 shifts, using eight dual basis changes and seeded constant flips. It computes the left coefficients by a full subset transform. A separate integer Walsh transform and dot product with the right signs give the reference answer. The observed magnitudes are all $1809/4096$. This optional check allocates dense arrays. The readout algorithm itself takes the sparse left input and one right bit.

## Solver contract

[hidden_layout.py](hidden_layout.py) implements the zero-radical case of exact paired layout recognition. Call `layouts(n, f, g)` with a positive width and two sets of monomial masks in paired coordinates. For example, mask 7 denotes the product of the first three variables, and mask 0 denotes a constant one. Terms have degree at most three. Repeated monomials must first cancel modulo two.

The iterator yields register widths, paired bases, the equality system’s nullity and the primitive block counts. An exhausted search with no answers means no admissible layout under the hypotheses. A nonzero radical raises `ValueError` because the input lies outside the routine’s scope. The solver never tests the sign promise or computes a circuit amplitude.
