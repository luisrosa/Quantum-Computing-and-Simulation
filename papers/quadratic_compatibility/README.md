# Quadratic constraints and exact sampling from quantum circuit path sums

[All eight papers](../README.md) · [Priority review](../../literature/M1-M4-M7.md) · [Formal scope](../../formal/STATEMENTS.md)

The tests $ab,ac$ become affine as soon as we fix $a$. The pair $ab,cd$ looks equally simple, yet its sum has rank four. The [opening example](main.pdf) explains why linear combinations control the cost.

We find a largest subspace of the supplied polarization span whose forms all have rank at most two. If its codimension is $c$, the search costs $2^{c+O(1)}\mathrm{poly}(N)$. We turn that subspace into at most $4\cdot 2^c$ signed quadratic terms and reuse the result across output queries. See the [source](main.tex) and [results and attribution](REVIEW.md).

## Main results and their costs

The scalar sum is `κ sum_x (-1)^Q(x) product_i 1[q_i(x)=0]`, with explicit quadratic Boolean ANFs and exact rational normalization. With free variables, the expansion holds **pointwise**, so we can reuse it in later contractions.

| Result | Inputs | Construction and use |
|---|---|---|
| Scalar preprocessing | Explicit quadratic phase and constraints | Solve affine equations and sum over the common radical in polynomial time. Track the absolute bound at each step. |
| Direct Fourier expansion | Supplied rank-h slice P | At most `2**(h+rho(P))` Gaussian terms/calls. The slice can mix internal and boundary coordinates. |
| Subspace search | Defect cap c for the entire test-polarization space | Decide and construct in `2**(c+O(1))*poly(N)`. Return a core basis and zero/common-factor/three-dimensional-support description. |
| Expansion using a core | Verified core of defect c | At most `4*2**c` terms, or `4*2**(h+c)` after a supplied initial rank-h slice. All affine parts and character factors are retained. |
| Reusable queries | An L-term Gaussian expansion | Affine-event sums and quadratic moments cost `L*poly(N)` per nonempty list. Products of independent expansions charge the pair count. |
| Output distribution | Cubic f(k,z), quadratic on each hidden fiber | For hidden-polarization map rank $s$, construction costs $\mathrm{poly}(N)(2^s+\sum_{j\in\mathcal J}2^{c_j+O(1)})$. A query costs $\mathrm{poly}(N)(1+\sum_{j\in\mathcal J_+}4\cdot2^{c_j})$. |
| Exact sampling | Unit total squared-fiber mass checked | A uniform integer of $B_{\ast}=b-d+r_{\ast}$ bits and at most $b$ prefix queries suffice. This bit budget is optimal in the worst case. Positive-mass affine conditioning has expected work independent of inverse event probability. |

Here $\mathcal J$ contains every slice that reaches the search after affine restrictions, even if the resulting indicator vanishes. The defect $c_j$ controls that search. Only the positive-mass slices $\mathcal J_+$ contribute to subsequent queries and to the maximum hidden rank $r_{\ast}$. The [two examples after Theorem 7.2](sections/08_output_laws.tex) include a normalized law with one surviving term despite $2^{t+1}$ planned branches on a discarded slice. The [output-law tests](../../tests/volume2/test_volume2_output_law.py) check both families through $t=6$.

Direct Fourier expansion remains available. A smaller repeated-query bound does not imply smaller setup cost for every instance. By default `compile_fiber_law` finds the minimum defect on each slice. Failed attempts count toward the same per-slice work cap. Passing an integer `max_core_defect` instead runs a single feasibility test. A loose cap can allow an unnecessarily large expansion. See the [matched query and feedback experiments](../../benchmarks/continuations/README.md).

A signed expansion allows cancellation. The squared amplitudes ensure nonnegativity, and we check the total mass separately. This scalar check does not verify translation orthogonality. Affine queries may depend on previous answers when all concern one fixed endpoint. If the next operation mixes amplitudes, the state left by a measurement matters. In [Section 9](sections/07_implementation.tex) two parity detectors have identical reports on every input yet produce different statistics after the same two Hadamards. Merging outcomes can reduce the number of fair bits needed for sampling.

## Recording intermediate parities

[Appendix C](sections/10_records.tex) assumes translation orthogonality. A clean register accumulates selected linear parities of hidden history bits and remains coherent until it is discarded. The original phase and the compiled slices suffice to calculate the change in the output law. They also let us decide whether the state is unchanged and, on failure, exhibit a distinguishing continuation. This costs only polynomial overhead over construction. Theorem C.3 shows that choosing an invisible record of maximum rank from a prescribed linear space is NP-hard even with logarithmic polarization parameter and zero residual defect. In the reduction a single probe distinguishes every failing choice with probability gap at least $1/16$.

The [record test](../../code/controlled_contraction/record_test.py) returns a witness on failure. The [worked example](../../research/hidden_records/README.md) shows why two individually invisible bits can have a visible parity.

## Search and certificates

For target dimension $d=r-c>0$, the search inspects at most $2^{c+1}-1$ forms, allowing a rank test, three factor tests and, only at $d=3$, a linear extension test for each. The [proof](sections/05_rank_two_cores.tex) includes the exhaustive pair search as a cost comparison. The implemented extension test starts with a single row plane.

The returned `coordinates` are bit masks selecting the original input polarizations for each basis vector. The `support` field gives a common factor or three independent covectors spanning a supporting space. Both fields are empty for the zero core. A work-cap exception interrupts the search before enumeration and gives no decision.

The [independent checker](../../literature/check_m4.py) verifies decisions, probe counts and positive witnesses against direct enumeration in four variables and a separate star-and-top oracle in five. It also exhausts the small coefficient spaces of seeded cases in 6 to 24 variables. The [formal scope](../../formal/STATEMENTS.md) lists the common-factor argument. The extension test and the complexity bound are proved in the manuscript.

## Reading route

1. [Theorem 4.2](sections/04_mixed_recognition.tex) recognizes a span whose elements all have rank at most two. [Section 3](sections/03_closed_preprocessing.tex) offers optional preprocessing for scalar sums.
2. [Theorem 5.4](sections/05_rank_two_cores.tex) finds a largest such subspace of an arbitrary span.
3. [Theorem 6.4 and Corollary 6.6](sections/06_gaussian_representations.tex) convert the constraints to a sum of signed terms and allow free variables.
4. [Theorems 7.2, 7.5 and 7.6](sections/08_output_laws.tex) construct the distribution, sample from it and determine the minimum worst-case number of fair bits.
5. [Sections 8](sections/09_boundaries.tex) and [9](sections/07_implementation.tex) discuss cost bounds, checks and the feedback experiment.
6. [Appendix A](sections/05_gaussian_quotient.tex) derives the quartic phase and the precision required by the pseudorandom generator. [Appendix B](sections/06_format_boundaries.tex) examines truncation error, linear restrictions and a nonlinear change of variables.

## Build and reproduce

Run from the repository root with Python 3.10 or later. Runtime code uses the standard library.

```bash
python3 papers/build.py quadratic_compatibility
python3 -B examples/coarse_computer.py
python3 -B tests/examples/check_histories.py
python3 literature/check_m4.py --repo
python3 code/controlled_contraction/controlled_constraints_checks.py --output-dir papers/quadratic_compatibility/verification
python3 code/controlled_contraction/controlled_structure_checks.py
python3 code/controlled_contraction/controlled_rerepresentation_checks.py --exhaustive-cores --output papers/quadratic_compatibility/verification_core_open.json
python3 -m unittest discover -s tests/volume2 -p test_volume2_output_law.py -v
python3 code/controlled_contraction/controlled_constraint_quotient.py --check --output papers/quadratic_compatibility/verification_quotient.json
python3 code/controlled_contraction/controlled_field_transport.py --self-test --output papers/quadratic_compatibility/verification_transport.json
```

The [implementation](../../code/controlled_contraction/) separates the following operations.

| Module | Entry points and scope |
|---|---|
| `controlled_constraints` | `evaluate_constraints` uses direct Fourier expansion or restrictions making all tests affine. |
| `controlled_rerepresentation` | `find_rank_two_core`, `convert_open` and `convert_near_rank_two` support a supplied initial restriction, including variables kept free. |
| `controlled_output_law` | `compile_fiber_law` provides `mass`, `mass_numerator`, `parity_expectation`, `sample_ticket`, `sample_minimal_ticket`, `sample_conditioned` and `minimum_random_bits`. |
| `controlled_constraint_quotient` | Computes the quartic phase and its exact coefficient before further affine restriction. |
| `controlled_field_transport` | Verifies the supplied finite-field change of variables and the phase identity. |

Current independent checks cover 4,168 exhaustive small phase/two-test systems, 6,545 rank-two triples, 2,825 alternating subspaces with 11,300 core decisions, 915 pointwise open-boundary comparisons, 16 focused output-law tests, 187 exact quotient checks, and 48 small field-transport comparisons plus the symbolic 62-variable example. The separate witness checker compares 22,600 decisions in four variables, 3,134 in five and 1,458 on larger inputs. The checks cover overlapping test populations. The [circuit comparison](../../tests/examples/check_histories.py) checks the compiled probabilities against direct integer evolution and independent affine reductions.

The code computes the quartic phase symbolically. The pseudorandom generator appears only in the proof. Reaching a work limit leaves the requested value undecided.
