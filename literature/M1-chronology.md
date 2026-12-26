# Which affine cancellations require higher rank?

[Manuscript, Appendix E](../papers/affine_cancellation/sections/12_chronology.tex) · [Earlier comparisons for M1](M1-M4-M7.md) · [Reproduction](../papers/affine_cancellation/README.md)

Review dated 25 December 2026. The main question is about **the same surviving histories**. If an endpoint-preserving affine involution cancels all nonfixed histories in pairs, can ordinary rank-one Hadamard eliminations produce exactly its fixed-set quotient, including the phase and endpoint?

**Finding.** The strongest claim relative to the sources below is the factorization criterion and its inheritance. The ingredients include known summation identities and a close precedent for the rank-one joining argument. I found no theorem in these sources factoring arbitrary productive affine involutions on literal real-gate histories into rank-one steps. This is a comparison with a bounded literature search. It leaves publication priority open.

## Statement tested against prior work

Write $K$ for the kernel of the linear part of the endpoint map. The Boolean phase $f$ satisfies the following condition if every nonzero subspace $L\le K$ admits a direction $e$ for which

$$
\Delta_e\Delta_\ell f(x)=\alpha(\ell)
\quad (x\in V,\ \ell\in L),\qquad 0\ne\alpha\in L^*.
$$

A separate choice of $e$ for each nonzero $\ell$ would prove vanishing correlations. The proof needs **one direction for a whole subspace**. Its role is to project a given displacement $h=Mx+\beta$ along $u=Me$ while preserving reversal on every input. The identity $\alpha(u)=1$ ensures that the rank drops by exactly one. A nested chain of projections, executed in reverse order on the successive quotients, gives exactly $h^{-1}(0)/\operatorname{im}M$. Agreement of the resulting amplitude vectors alone would be weaker.

There are three further obligations.

1. A single Hadamard coordinate works on a whole hidden subspace at the gate where its projection first leaves the old kernel. This proves the condition on literal basis-input histories over $H,Z,CZ,CCZ$.
2. After a rank-one reduction in coordinates $f=ab+g(b,z)$, a witness may point out of the slice $b=0$. Lifting a hidden subspace by a graph in the $a$ coordinate corrects this problem. The factorization then gives inheritance for every permitted rank.
3. For a cubic, one can compute the entire space of possible witness directions for a current subspace $U$ by contracting the cubic polarization against $U$. Nonzero bilinear rows cut down $U$ one dimension at a time. The first cut of any particular $L$ certifies that subspace. A zero matrix on nonzero $U$ certifies failure. Thus verification does not enumerate subspaces.

None of these assertions requires an algorithm testing whether an arbitrary presentation came from a circuit.

## Closest overlap

[Amy and Stinchcombe, *Polynomial-Time Classical Simulation of Hidden Shift Circuits via Confluent Rewriting of Symbolic Sums*](https://doi.org/10.22331/q-2025-12-02-1926) is the primary comparison. The numbering below refers to the [preprint](https://arxiv.org/pdf/2408.02778).

| Place | What overlaps | Where the statements differ |
|---|---|---|
| [Definition 10](https://arxiv.org/pdf/2408.02778#page=11) | The restricted Hadamard-pair rule allows a replacement depending on at most one variable. In coordinates adapted to a rank-one pivot, the replacement is just zero. | M1 finds directions after arbitrary affine changes of history coordinates. It allows a whole affine involution as a primitive move. |
| [Example 6](https://arxiv.org/pdf/2408.02778#page=12) | Two substitutions produce presentations related by an affine transformation, with different numbers of syntactically eliminable variables. | The issue is already explicit in that paper. M1 searches the hidden space intrinsically and transports the phase and endpoint together. Example 6 motivates this distinction. |
| [Lemma 17](https://arxiv.org/pdf/2408.02778#page=19) | Joining competing Hadamard eliminations using compatible substitutions and their common kernel closely anticipates the rank-one diamond. | M1 expresses the two outcomes using the mixed derivative of the two hidden directions. Zero gives commuting eliminations. One identifies unique common representatives. This local calculation is a secondary contribution. |
| [Theorem 19](https://arxiv.org/pdf/2408.02778#page=20) | Confluence for their specified rewrite system modulo simple equivalence. | M1 proves uniqueness of the terminal affine class from a fixed presentation under its own different rule set. The extension to arbitrary productive ranks uses factorization and inheritance. The two confluence statements have different domains, rules and equivalences. |

The restricted system also has elimination and zero rules. M1 works with normalized real histories and fixes the output labels throughout. It would be misleading to claim the first confluent path-sum procedure or to describe M1 as settling confluence for an arbitrary unrestricted symbolic system.

## Other primary comparisons

| Work | Relevant result | Assessment |
|---|---|---|
| [Montanaro, Proposition 1](https://arxiv.org/pdf/1607.08473#page=3) | Real circuit amplitudes as gaps of low-degree Boolean polynomials. | The circuit representation is prior work. The point here is how every hidden subspace behaves under the ordered gate construction. |
| [Amy, §3.2, Figure 2 and §4](https://arxiv.org/pdf/1805.06908#page=9) | Hadamard-pair summation, substitution and the limits of uniqueness of the resulting forms. | Rank-one elimination itself is standard. The more general substitution rule can directly solve some examples terminal for the affine system. |
| [Vilmart, Theorem 5.3](https://arxiv.org/pdf/2307.14223#page=19) | Equational completeness in the Toffoli–Hadamard fragment. | A derivation of semantic equality may go through other expressions. This leaves the specific descending factorization and its quotient map to be proved. |
| [Amy, Definition 3.6 and Proposition 3.8](https://arxiv.org/pdf/2306.16369#page=8) | A unique normal form that explicitly represents the computational-basis amplitudes of a vector. | M1's terminal class is relative to one starting presentation. Two equivalent circuits need not yield isomorphic irreducible histories. |
| [Amy and Lunderville, Proposition 21](https://arxiv.org/pdf/2410.23493#page=22) | Path-sum simplification can sharpen a classical relational abstraction. | Their output is a relation used in program optimization. Here the objects preserved include phase, affine endpoint and the partition of fixed histories into displacement cosets. |
| [Huang et al., §2.2 and Figure 1](https://arxiv.org/pdf/2604.24504#page=6) | Symbolic path-pair cancellation within a circuit equivalence procedure using weighted model counting. | Pairing opposite phases is established. M1 asks whether every productive affine pairing on this domain admits an exact quotient through rank-one pairings. |

## Where the claim stops

- **Balance is weaker.** The six-variable contracted block is balanced and has a rank-three move but no rank-one move. Its literal realization has sixteen history bits and eight rank-one deletions. Both give the same eight amplitudes. The distinction concerns the presentation to which the rules are applied.
- **An irreducible history can be easy.** The literal phase $a(x+yz)$ with endpoint $(x,y,z)$ has no affine move, yet summing out $a$ directly enforces $x=yz$. Independent copies have arbitrarily many terminal hidden bits. The result supplies a polynomial reduction pass with no general polynomial readout guarantee.
- **No claim of a canonical coordinate list.** Different eliminations may choose different bases. The proof identifies terminal objects only up to an affine bijection preserving phase and output exactly. It gives no algorithm for comparing arbitrary terminal objects.
- **No comparison of derivation lengths.** A supplied bounded-rank shear can also be handled by splitting on its control bits. The obstruction in the contracted block only rules out a first global rank-one step.

### Equal states with different terminal classes

For a concrete distinction from semantic normal forms, take the endpoint $(x,y,z,w)$ and phases
$$
f=a(x+yz),\qquad g=a(x+yz)+xw(y+1).
$$
Start four zero wires with Hadamards, apply $CCZ$ to the first three, then apply $H$ to the first wire. This gives $f$. For $g$, append $CZ$ on wires 1 and 4 and $CCZ$ on wires 1, 2 and 4. The extra phase vanishes on the support $x=yz$, so all amplitudes agree. Both histories are terminal since the sole hidden derivative is $x+yz$. A bijective affine change fixing the output must send $a$ to $a+L(x,y,z,w)$ for an affine $L$. The difference $L(x,y,z,w)(x+yz)$ has no $xyw$ term, so such a change cannot transport $f$ to $g$. The terminal-graph test also checks all 32 possible relabelings.

## Search and reproducible checks

Searches combined “path sums” and “sum-over-paths” with affine equivalence, Hadamard elimination, confluence, symbolic rewriting, normal forms, and affine sign-reversing involutions. The comparison checks the actual hypotheses and outputs of the cited passages. Other terminology outside path-sum rewriting could conceal further overlap.

The [independent small-instance checks](../tests/affine_cancellation/test_chronology.py) enumerate displacement maps by their image subspace and a surjection from its quotient, then check reversal pointwise. They compare direct and factored projections on the surviving inputs and enumerate affine relabelings of the small terminal histories. The [production test](../code/affine_cancellation/cancellation.py) instead uses cubic contractions and binary linear algebra. The finite checks help distinguish the hypotheses and detect implementation mistakes. The general argument is in Appendix E.
