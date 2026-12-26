# Approximating cubic phase states by sums of stabilizers and tensor networks

[All eight papers](../README.md) · [Priority review](../../literature/M5-M6.md) · [Formal scope](../../formal/STATEMENTS.md)

[Paper](main.pdf) · [Source](main.tex) · [Proof guide](REVIEW.md) · [Numerical checks](check_complex.py) · [Sign checks](../../research/cubic_walsh/check_readout.py)

Two vectors with very large norms can nearly cancel. We allow a sum of $J$ stabilizers and a physical tensor network of maximum bond $D$ to do exactly that. For our cubic phase states, one of the two budgets must grow exponentially at any fixed Euclidean error below one. Yet we compute the sign of the pair's Walsh overlap in linear word operations given the graph and shift.

**Would local measurements notice the error?** Yes. [Corollary 7](local_measurements.tex) gives bounded-size Pauli measurements on the first state. Any common substitute chosen before the setting incurs at least a constant mean error unless one of its two budgets grows exponentially. The bound also holds for probability mixtures of such substitutes. A direct classical sampler draws the full record of each setting exactly. It uses uniform bits and a Boolean derivative. These records do not determine the state. A separate experiment recovers a shift invisible to all these checks.

**What if no one supplies the graph or shift?** On a promised pair in unknown dual linear coordinates, Theorem 5 needs only the left polynomial and the right constant bit. It identifies the control bit by a rank test, removes the unused positions by a second radical, then solves for the part of the shift that determines the sign. [Read the proof](readout.tex) · [Alternative proofs](alternatives.tex) · [Compare prior work](../../literature/M6-readout.md).

The polynomials specify signs that separately prepared copies cannot reveal when the promise allows a constant flip. Adding one to the second polynomial reverses the signed overlap and leaves both density operators unchanged.

[Corollary 6](estimate.tex) estimates the value on the same inputs without a degree bound on the graph. The squared bias is a mean of quadratic sums. Its Fourier weights are nonnegative and sum to one, so it suffices to average over a small-bias set of directions. Two shortcuts omit a provably small correction or enumerate a small register exactly.

## How the proof fits together

| Result | Role |
|---|---|
| Lemma 2 | We eliminate the rank-$d$ matrix across a cut while mixing at most $d+1$ columns at a time. This controls cancellation. |
| Proposition 3 | The overlap has the sign of one cubic phase at the supplied shift. This calculation is independent of the approximation bound. |
| Theorem 4 | A single restriction keeps the disjoint CCZ triples and the crossing edges needed for both factors of the squared error bound. The numerical exponent comes from [Labib and Russo, public preprint, Theorem 1](https://arxiv.org/pdf/2612.22763v1#page=2). |
| Theorem 1 | Every order of a train and every binary tree has a balanced cut on the vertex qubits. Expansion gives a large matching there. |
| Theorem 5 | One-sided sign recovery works with arbitrary dual linear changes and constant flips. For the state lower bound we can hide the physical wires by a permutation. |
| Corollary 6 | Averaging quadratic derivatives estimates the squared bias needed for the value. |
| Corollary 7 | The finite bound limits the probability of every joint string of check results. Entropy then forces a positive mean fraction of violations. |

Before using any external exponent, Theorem 4 gives the squared-error bound

$$
d_{J(D+1)}(C_{\lceil m/2\rceil})^2\thinspace  [1-D(3/4)^p]_+ .
$$

Here $d_s$ is the distance to sums of $s$ scaled stabilizers, $C_b$ is a product of $b$ CCZ states and $p$ is the induced crossing matching size. The finite numerical bound, the asymptotic approximation theorem and the local measurement lower bound use the external estimate. The sign calculations and direct sampler are independent of it.

We allow the order or tree to depend on the state. The proof needs one physical cut where the network contribution has low rank. A global change of Clifford basis or a sum of trains with unrelated orders requires a separate rank argument.

## Rebuild and check

From the repository root, with TeX Live and Python 3.10 or newer installed, run

~~~sh
python3 papers/build.py mixed_representation
python3 papers/mixed_representation/check_complex.py
python3 -B research/cubic_walsh/check_readout.py
python3 -B research/cubic_walsh/check_records.py
python3 -B tests/examples/check_m6.py
~~~

The build writes **build/standalone/mixed_representation/main.pdf**. Use enabled assertions throughout. The second and fourth commands require NumPy. The second checks cofactor contractions with a coordinate dictionary and graph biases at small sizes. The CCZ estimate is an external theorem.

The third command uses the standard library. It compares the [rank and centroid methods](../../research/cubic_walsh/one_sided_readout.py) against the known graph sign on 24 transformed pairs. It separately computes complete Walsh sums on 28 disjoint-triple variants and 961 additional width-nine examples. The estimator runs with and without the two shortcuts. Inputs outside the promised family can give arbitrary answers. Neither method certifies membership.

The [record checks](../../research/cubic_walsh/check_records.py) compare all five color settings on a 20-bit slice, test the single-site and color marginals on complex inputs and check interference with an unread register.

The [triangle example](../../tests/examples/check_m6.py) illustrates the cost of the estimator. At register width $r=22$ and tolerance $1/2000$, the full construction would evaluate $q^2=65536^2$ quadratic sums. When dropping the correction fails the error test, we enumerate the register exactly for $r\le20$, and also for $21\le r\le24$ if $r\thinspace 2^{r-1}\le q^2$. The table uses at most 16 MiB. The triangle needs 4 MiB and 46,137,344 subset updates.
