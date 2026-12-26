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

## Solver contract

[hidden_layout.py](hidden_layout.py) implements the zero-radical case of exact paired layout recognition. Call `layouts(n, f, g)` with a positive width and two sets of monomial masks in paired coordinates. For example, mask 7 denotes the product of the first three variables, and mask 0 denotes a constant one. Terms have degree at most three. Repeated monomials must first cancel modulo two.

The iterator yields register widths, paired bases, the equality system’s nullity and the primitive block counts. An exhausted search with no answers means no admissible layout under the hypotheses. A nonzero radical raises `ValueError` because the input lies outside the routine’s scope. The solver never tests the sign promise or computes a circuit amplitude.
