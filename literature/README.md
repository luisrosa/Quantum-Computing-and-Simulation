# Literature and priority review

**25 December 2026 · Eight research drafts**

What would an earlier result need to do to subsume each claim? I compared the inputs it has access to, the field and promises, the output it constructs, the error measure and the work it charges. I also checked whether a short combination of known results already does the job. The [short assessments](../papers/LITERATURE.md) summarize the claims. The three detailed comparisons below contain the sources, derivations, search terms and remaining challenges.

[Preprint chronology](PREPRINTS.md) lists 75 arXiv records by first submission date, with a cross-reference to each paper. The versions cited below determine the actual comparisons.

## What changed after comparison

| Paper and evidence | What the literature already supplies | Narrow question for priority review |
|---|---|---|
| [M1](M1-M4-M7.md#theorem-31-and-the-rank-one-case) | Hadamard-pair elimination, equal-magnitude paths and permutation phases | Does an earlier block elimination preserve every normalized endpoint amplitude **and** the translation identities needed for iteration? The all-ranks obstruction concerns a fixed presentation. |
| [M2A](M2A-M2B-M3.md#what-a-cut-knows) | Code trellises, rank-based contraction and disjoint-minor interpolation | Does an earlier deterministic bound charge the residual absolute mass after affine merging, including the cost of the requested precision? |
| [M2B](M2A-M2B-M3.md#from-pauli-paths-to-a-small-constraint-system) | Pauli paths, weighted model counting, constraint propagation and Fourier duality | Does an earlier method construct the same grouped parameter from a circuit and return an exact answer or a certified small value at that cost? Shared quadratic estimates count once across M2A and M2B. |
| [M3](M2A-M2B-M3.md#interpolating-the-data) | Rotation folding, trigonometric interpolation, derivative data and missing-sample recovery | Does a prior certificate include the work spent on failed evaluations, the surviving nodes and the precision needed at those nodes? |
| [M4](M1-M4-M7.md#classifying-the-whole-span-versus-finding-a-core) | The star/top classification of decomposable spaces, Gaussian marginalization and dyadic sampling | Can an earlier algorithm **find** a bounded-codimension core inside the supplied span and turn it into reusable open sums with the stated costs? |
| [M5](M5-M6.md#recognizing-a-return-to-one-gaussian) | Exact skeleton formulas, the residual score and a polynomial decision test for stabilizer states given train cores | Can an earlier algorithm construct the train or a rank witness from a succinct signed list with the same access and bit cost? Which queries suffice for reconstruction? |
| [M6](M5-M6.md#from-the-frame-to-a-distance-bound) | A complex projection formula and the imported quantitative CCZ estimate | Does an earlier inequality cover dictionary terms **plus** one low-rank term, coherently and at fixed error, allowing arbitrary complex cancellation on the required physical cut? |
| [M7](M1-M4-M7.md#theorem-61-and-the-scope-of-hardness) | Uniqueness of indecomposable summands over arbitrary fields, constraint algorithms and efficient edge domination | Does an earlier reduction preserve dual pairing, the binary field and lower-degree exclusions? The hardness construction concerns recognition without a sign promise. |

## Read the comparisons

1. [M1, M4 and M7](M1-M4-M7.md) trace the distinction between using a witness and discovering it. A [supplemental M4 argument](M1-M4-M7.md#supplemental-observation-pending-review) replaces an enumeration of pairs with linear systems. It includes [finite checks](check_m4.py) and remains separate from the bound in the manuscript.
2. [M2A, M2B and M3](M2A-M2B-M3.md) compare the intermediate representations, the exact work and the cost of a reliable additive answer. Each section proposes a matched comparison.
3. [M5 and M6](M5-M6.md) give the fourth-moment deduction, identify the preexisting residual score and projection identity, and distinguish approximation classes by the cancellation and cuts they allow.

## How to read a priority judgment

A direct precedent gets credit even when the notation differs. An elementary deduction from earlier work is weaker evidence of originality than a theorem that needs a new argument. For the remaining questions I found no equivalent end-to-end result in the sources compared. This is a scoped negative search result. It cannot establish first discovery, correctness or priority of public disclosure. A dated draft or private commit alone supplies no public priority record.

The reviews identify primary statements and versions where available. Abstract-only comparisons are flagged. Search dates apply to the review, and a preprint’s first posting may precede the version containing a particular theorem. New papers, different terminology and unindexed proceedings can change the assessment.

For independent review I would start with **M6, Lemma 2 and Theorem 1**, and **M7, Theorems 3.1 and 6.1**. An earlier inequality or reduction answering either question above would materially change the claim. Please include the precise statement and the translation of hypotheses in a [report](../CONTRIBUTING.md).
