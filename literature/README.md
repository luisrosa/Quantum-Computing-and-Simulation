# Literature and priority decisions

26 December 2026 · Eight research drafts

**What changes if we give the algorithm the answer to one of its intermediate problems?** Give it a low-rank basis, and several conversion formulas are standard. Give it only the circuit or a list of coefficients, and it still has to discover that basis or explain why it cannot. We use that distinction throughout the comparisons.

The [statement-by-statement record](../papers/LITERATURE.md) assigns credit for all 156 numbered results. The [preprint chronology](PREPRINTS.md) lists 90 public arXiv records, links the other public preprints used in M6 and separates submission dates from the versions used in the comparisons. The [proof index](../formal/STATEMENTS.md) records what Lean verifies. Each answers a different question.

Two focused comparisons address the [chronological rank-one theorem](M1-chronology.md) and [one-sided sign recovery](M6-readout.md). Both specify the input and equivalence relation before comparing conclusions.

## Decisions by paper

| Paper | Established work we use | What we claim here |
|---|---|---|
| [M1](M1-M4-M7.md) | Circuit polynomials, Hadamard elimination, coset averaging and permutation phases | The quotient preserves every normalized endpoint amplitude and the translation identities needed for iteration. For literal histories, higher-rank moves factor into rank-one steps. A contracted family excludes all affine first moves. |
| [M2A](M2A-M2B-M3.md) | Code trellises, disjoint-minor interpolation, low-rank contraction and cancellation before taking absolute values | We account for deterministic precision after merging proportional rows on an affine fiber, including the cost of the suffix calls. |
| [M2B](M2A-M2B-M3.md) | Pauli propagation, weighted model counting, factor-graph duality and the packing recurrence shared with M2A | The grouped constraint system yields an exact answer or a smallness certificate for the entire expectation. We count the common additive exponent once. |
| [M3](M2A-M2B-M3.md) | Rotation folding, Hermite interpolation and recovery of missing derivative samples | We charge failed circuit evaluations and certify the answer using the actual surviving nodes and precision. |
| [M4](M1-M4-M7.md) | The star and top classification, quadratic marginalization and dyadic sampling | We find a bounded-codimension core from a basis of the supplied span and compile the resulting sums for repeated probability queries. |
| [M5](M5-M6.md) | Skeleton formulas, residual scores, projection bounds and stabilizer recognition with access to the cores | We construct a train or rank witness from a succinct signed sum. Separate guarantees specify the queries used to recover a Gaussian and the cost of checking every switch. |
| [M6](M5-M6.md) | A complex projection identity, graph-state cut ranks and an exponential CCZ estimate | We prove a joint fixed-error obstruction that allows cancellation between the stabilizer sum and one physical network. It also gives a local test that an exact classical sampler can reproduce even when every small replacement state in that class fails. On the promised family the overlap sign is computable from one polynomial and a constant, even in unknown dual coordinates. |
| [M7](M1-M4-M7.md) | Uniqueness of indecomposable summands, constraint algorithms and efficient edge domination | We enforce the dual pairing and lower-degree exclusions in characteristic two, and prove NP-completeness for exact recognition without the sign promise. |

## Three comparisons worth reading in full

The [M1, M4 and M7 comparison](M1-M4-M7.md) explains how to tell whether knowing a classification suffices to construct the required witness. For M4, the [independent test](check_m4.py) and the [implementation](../code/controlled_contraction/controlled_rerepresentation.py) use different computations to check the same search rule.

The [M2A, M2B and M3 comparison](M2A-M2B-M3.md) tracks what changes when the algorithm must pay for precision, unsuccessful work and the actual representation of its input. In particular, it separates a packing argument shared by two papers from the output guarantee peculiar to the Pauli constraints.

The [M5 and M6 comparison](M5-M6.md) derives an earlier stabilizer decision procedure from two results, gives a second reconstruction method with access to the tensor cores and identifies the projection identity used in the joint lower bound.

## Method

For each comparison we matched the field, promise, input access, output, accuracy and cost. We credit a prior result if it gives the step directly or by a short specialization, including when it uses different terminology. The individual reviews list sources, versions and search terms. We also checked original titles and authors for earlier public copies of these drafts.

Our contribution claims concern the differences stated above. We date prior results by public evidence and limit the comparisons to the claims and sources we could check. If an earlier result supplies the same guarantee, a [precise reference and translation of its assumptions](../CONTRIBUTING.md) lets us correct the record.
