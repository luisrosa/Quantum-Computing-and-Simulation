# Quadratic Compatibility Constraints and Certified Contraction

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

**Constructive Gaussian Representations and Exact Output Laws**

A list of rank-two tests can hide a rank-four sum. The [opening example](main.pdf) shows why the span matters. Section 5 asks how many directions we must discard before every remaining form has rank at most two. Sections 6–7 turn a witness into a signed Gaussian expansion and use it to answer many queries about the same output law. See the [source](main.tex) and [literature comparisons and review questions](REVIEW.md).

## Main results and their costs

The input chart is `κ sum_x (-1)^Q(x) product_i 1[q_i(x)=0]`, with explicit quadratic Boolean ANFs and exact rational normalization. Its open version retains boundary coordinates and is converted **pointwise**, with the original boundary unchanged.

| Result | Input contract | Construction and use |
|---|---|---|
| Closed preprocessing | Explicit quadratic chart | Affine saturation and joint phase/test-radical reduction terminate polynomially; exactness and counting-envelope changes are retained. |
| Mixed direct baseline | Supplied rank-h slice P | At most `2**(h+rho(P))` Gaussian terms/calls. The slice can mix internal and boundary coordinates. |
| Complete core discovery | Defect cap c for the entire test-polarization space | Decide and construct in `2**(2*c+O(1))*poly(N)`; return a core basis and zero/common-factor/three-dimensional-support description. |
| Core-complement expansion | Verified core of defect c | At most `4*2**c` terms, or `4*2**(h+c)` after a supplied initial rank-h slice. All affine parts and character factors are retained. |
| Reusable queries | An L-term Gaussian expansion | Affine-event sums and quadratic moments cost `L*poly(N)` per query; products of independent expansions charge the pair count. |
| Complete quadratic-fiber law | Cubic f(k,z), quadratic on each hidden fiber | With pencil rank s and slice defects c_j, setup is `poly(N)*(2**s + sum_j 2**(2*c_j+O(1)))`; query work is `poly(N)*sum_j 4*2**c_j`. |
| Exact sampling | Unit total squared-fiber mass checked | One b-bit ticket and b event queries; the optimal worst-case budget is `B*=b-d+r_*`. Positive-mass affine conditioning has expected work independent of inverse event probability. |

Direct dualization remains an available fallback. A smaller repeated-query bound does not imply smaller setup cost for every instance. The law constructor's runtime uses one cap C across slices; the capped search is charged in C, even if the accepted actual defect is smaller. Incremental minimum-defect search is proved separately.

The signed Gaussian expansion is not a probability mixture. Full-law positivity comes from the squared-fiber identity; normalization is checked exactly. That scalar check does not verify every displacement balance identity. Terminal output laws preserve diagonal observables, not arbitrary coherent continuations. The minimum-bit theorem applies to the raw injective endpoint law; merged observations may need fewer bits.

## Further check

A [supplemental argument](../../literature/M1-M4-M7.md#supplemental-observation-pending-review) reduces the proposed search cost to `2**(c+O(1))*poly(N)` by solving for an extension of one row plane. It has a [separate finite test](../../literature/check_m4.py). The table above follows the manuscript and its implementation.

## Reading route

1. `sections/02_model.tex` defines the exact input and Gauss arithmetic; `03_closed_preprocessing.tex` supplies the optional closed front end.
2. `04_mixed_recognition.tex` gives the direct/mixed baseline and complete whole-span rank-two recognizer.
3. `05_rank_two_cores.tex` proves complete small-defect core discovery and disjoint affine cells.
4. `06_gaussian_representations.tex` proves open Gaussian marginalization, reusable closed/open core contraction, mixed slicing and query closure.
5. `08_output_laws.tex` derives squared-fiber weights, pencil slicing, full laws, affine conditioning and exact/minimal-bit sampling.
6. `09_boundaries.tex` states the format limits; `07_implementation.tex` describes the actual entry points.
7. Appendix A (`05_gaussian_quotient.tex`) retains the full quartic quotient and normalized PRG interface. Appendix B (`06_format_boundaries.tex`) retains rank-tail calculations, the complete Gold mixed-exponent proof and verified nonlinear field transport.

## Build and reproduce

Run from the repository root with Python 3.10 or later. Runtime code uses the standard library.

```bash
python3 papers/build.py quadratic_compatibility
python3 code/controlled_contraction/controlled_constraints_checks.py --output-dir papers/quadratic_compatibility/verification
python3 code/controlled_contraction/controlled_structure_checks.py
python3 code/controlled_contraction/controlled_rerepresentation_checks.py --exhaustive-cores --output papers/quadratic_compatibility/verification_core_open.json
python3 -m unittest discover -s tests/volume2 -p test_volume2_output_law.py -v
python3 code/controlled_contraction/controlled_constraint_quotient.py --check --output papers/quadratic_compatibility/verification_quotient.json
python3 code/controlled_contraction/controlled_field_transport.py --self-test --output papers/quadratic_compatibility/verification_transport.json
```

The main entry points are `evaluate_constraints`, `find_rank_two_core`, `convert_open`, `convert_near_rank_two`, and `compile_fiber_law`, in the corresponding modules under `code/controlled_contraction/`. The closed dispatcher does not automatically optimize over the separate open/core conversion APIs. The returned law exposes exact `mass`, `mass_numerator`, `parity_expectation`, `sample_ticket`, `sample_minimal_ticket`, `sample_conditioned`, and `minimum_random_bits` interfaces.

Current independent checks cover 4,168 exhaustive small phase/two-test systems, 6,545 rank-two triples, 2,825 alternating subspaces with 11,300 core decisions, 915 pointwise open-boundary comparisons, 13 focused output-law tests, 187 exact quotient checks, and 48 small field-transport comparisons plus the symbolic 62-variable example. These validate implementation mechanisms; they are not proofs of external novelty or comparative speed.

The constrained quartic quotient is symbolic and retains its support equations. Its witness reports the coefficient before any later affine saturation. The PRG estimator remains a theorem-level imported backend, not a runtime estimator. Field frames and image phases are supplied certificate data. Exceeded caps or rejected structural hypotheses provide no approximate scalar answer.
