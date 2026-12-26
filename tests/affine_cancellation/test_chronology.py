"""Appendix E checks using independent truth tables on explicitly small domains."""
import random
import unittest
from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code" / "affine_cancellation"))
from cancellation import (
    AffineCertificate, BooleanPolynomial, History, apply_sequence, common_cubic_radical,
    factor_affine_certificate,
    extract_real_history, mixed_difference_test, rank_three_block_family,
    reduce_chronological, reduce_separated_blocks,
)

if not __debug__:
    raise SystemExit("Run without -O so all checks are active")


def span(columns):
    """Evaluate the binary linear map with the specified columns at all inputs."""
    values = [0]
    for col in columns:
        values += [v ^ col for v in values]
    return tuple(values)


def extend(start, universe):
    basis = []
    space = set(start)
    for x in sorted(universe):
        if x not in space:
            basis.append(x)
            space |= {x ^ y for y in space}
    assert space == set(universe)
    return basis


@lru_cache(None)
def subspaces(universe):
    """All subspaces, produced by adding one independent direction at a time."""
    seen = {frozenset({0})}
    level = seen.copy()
    while level:
        level = {s | frozenset(y ^ x for y in s) for s in level for x in universe if x not in s} - seen
        seen.update(level)
    return tuple(sorted(seen, key=lambda s: (len(s), sorted(s))))


def moves(f, kernel, counter):
    """Enumerate productive affine reversals, directly from their definition.

    Their images L are nonzero subspaces of the endpoint kernel. Since M^2=0
    and a fixed point exists, h factors through V/L, maps onto L and has an
    arbitrary offset in L. These conditions also suffice for the affine and
    involution requirements. Test the phase separately on every input.
    """
    V = range(len(f))
    for L in subspaces(kernel):
        if len(L) == 1 or len(L) ** 2 > len(f):
            continue
        reps = span(extend(L, V))
        place = {x ^ l: j for j, x in enumerate(reps) for l in L}
        r = len(L).bit_length() - 1
        width = len(reps).bit_length() - 1
        for cols in product(sorted(L), repeat=width):
            linear = span(cols)
            if set(linear) != L:
                continue
            for beta in L:
                counter['candidates'] += 1
                if all((f[x] ^ f[x ^ l]) == bool(l)
                       for x in V for l in (linear[place[x]] ^ beta,)):
                    counter[r] += 1
                    yield tuple(linear[place[x]] ^ beta for x in V)


def witness(f, L):
    """Check every potential mixed-difference direction until one works."""
    for e in range(1, len(f)):
        a = {l: f[0] ^ f[e] ^ f[l] ^ f[e ^ l] for l in L}
        if any(a.values()) and all((f[x] ^ f[x ^ e] ^ f[x ^ l] ^ f[x ^ e ^ l]) == a[l]
                                    for x in range(len(f)) for l in L):
            assert all(a[x ^ y] == (a[x] ^ a[y]) for x in L for y in L)
            return e, a
    return None


def quotient(f, p, h):
    """Construct free coordinates on S/L and a table mapping S onto S/L."""
    L = frozenset(h)
    S = [i for i, v in enumerate(h) if v == 0]
    z = S[0]
    reps = [v ^ z for v in span(extend(L, [s ^ z for s in S]))]
    which = {x ^ l: j for j, x in enumerate(reps) for l in L}
    assert set(which) == set(S) and len(reps)*len(L)**2 == len(f)
    assert all((f[x], p[x]) == (f[reps[which[x]]], p[reps[which[x]]]) for x in S)
    return (tuple(f[x] for x in reps), tuple(p[x] for x in reps)), which


def affine(table):
    return all(table[x ^ y] == (table[x] ^ table[y] ^ table[0])
               for x in range(len(table)) for y in range(len(table)))


def check_factorization(f, p, h, valid):
    """Project repeatedly, then execute the induced rank-one quotients."""
    chain = [h]
    while len(set(chain[0])) > 2:
        g = chain[0]
        e, a = witness(f, frozenset(g))
        u = g[e] ^ g[0]
        assert a[u] == 1
        smaller = tuple(l ^ (u if a[l] else 0) for l in g)
        assert smaller in valid and 2 * len(set(smaller)) == len(set(g))
        chain.insert(0, smaller)

    (direct_f, direct_p), direct = quotient(f, p, h)
    current = {x: x for x in range(len(f))}
    for g in chain:
        induced = [None] * len(f)
        for x, z in current.items():
            shift = z ^ current[x ^ g[x]]
            assert induced[z] in (None, shift)
            induced[z] = shift
        assert len(set(induced)) == 2 and affine(induced)
        assert all(f[z ^ v] ^ f[z] == bool(v) and p[z ^ v] == p[z] and induced[z ^ v] == v
                   for z, v in enumerate(induced))
        (f,p), down = quotient(f, p, induced)
        current = {x: down[z] for x,z in current.items() if z in down}
    assert current.keys() == direct.keys()
    sigma = [None] * len(direct_f)
    for x, z in direct.items():
        assert sigma[z] in (None, current[x])
        sigma[z] = current[x]
    assert sorted(sigma) == list(range(len(f))) and affine(sigma)
    assert tuple(f[i] for i in sigma) == direct_f and tuple(p[i] for i in sigma) == direct_p


def check_backend(f, p, valid):
    """Compare the production factors and direct quotient by original cosets."""
    n = len(f).bit_length() - 1
    def rows(table, width):
        columns = [table[1 << i] ^ table[0] for i in range(n)]
        return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(columns)) for i in range(width))

    # Recover this reachable presentation from the independent truth tables.
    coefficients = list(f)
    for i in range(n):
        for j in range(len(f)):
            if (j >> i) & 1:
                coefficients[j] ^= coefficients[j ^ (1 << i)]
    phase = BooleanPolynomial(n, (i for i, c in enumerate(coefficients) if c))
    history = History(phase, rows(p, max(p).bit_length()), p[0])

    def partition(result):
        reduced = result.history
        groups = {}
        for z in range(1 << reduced.phase.n):
            fiber = {z}
            for step in reversed(result.reductions):
                fiber = {step.lift_history(x, a) for x in fiber for a in range(1 << step.rank)}
            groups[frozenset(fiber)] = (reduced.phase(z), reduced.endpoint(z))
        return groups

    for h in valid:
        supplied = AffineCertificate(rows(h, n), h[0])
        direct = apply_sequence(history, [supplied])
        split = factor_affine_certificate(history, supplied)
        assert split == apply_sequence(history, split.certificates)
        assert [s.rank for s in split.reductions] == [1] * direct.reductions[0].rank
        expected = {frozenset(x ^ v for v in set(h)): (f[x], p[x])
                    for x in range(len(f)) if not h[x]}
        assert partition(split) == partition(direct) == expected


def canonical(f, p):
    """Small terminal forms are compared up to every affine relabeling."""
    V = range(len(f))
    d = len(f).bit_length() - 1
    assert d <= 4
    return min(tuple((f[x ^ z], p[x ^ z]) for x in images)
               for columns in product(V, repeat=d) for images in (span(columns),)
               if len(set(images)) == len(f) for z in V)


def check(name, history, raw=True):
    counts = Counter()
    @lru_cache(None)
    def visit(f, p):
        counts['states'] += 1
        K = frozenset(x for x in range(len(f)) if p[x] == p[0])
        assert affine(p)
        assert all(sum((-1)**(f[x] ^ f[x ^ h]) for x in range(len(f))) == 0
                   for h in K if h)
        valid = set(moves(f, K, counts))
        P = all(witness(f, L) is not None for L in subspaces(K) if len(L)>1)
        if not raw:
            assert not P and valid and all(len(set(g)) > 2 for g in valid)
            return None
        assert P
        if not valid:
            return tuple(zip(f,p)) if counts["states"]==1 else canonical(f,p)
        check_backend(f, p, valid)
        assert any(len(set(h)) == 2 for h in valid)
        for h in valid:
            if len(set(h)) > 2:
                check_factorization(f, p, h, valid)
        normal = {visit(*quotient(f, p, h)[0]) for h in valid}
        assert len(normal) == 1
        return normal.pop()
    V = range(1 << history.phase.n)
    ans = visit(tuple(history.phase(x) for x in V), tuple(history.endpoint(x) for x in V))
    assert mixed_difference_test(history).passed == raw, name
    if raw:
        assert len(ans) == 1 << reduce_chronological(history).history.phase.n, name
    return counts


def H(*indices):
    return [('H', i) for i in indices]


def literal_block():
    """Expand the two CNOTs and three Toffolis in the six-variable example."""
    gates = H(0, 1, 2)
    for wires in [(2, 0), (1, 2), (1, 2, 0), (0, 1, 2), (0, 2, 1)]:
        diagonal = ('CZ' if len(wires) == 2 else 'CCZ', *wires)
        gates += H(wires[-1]) + [diagonal] + H(wires[-1])
    return extract_real_history(3, gates + H(0, 1, 2))


class ChronologyTests(unittest.TestCase):
    def test_all_moves_and_terminals(self):
        ccz = [('CCZ', 0, 1, 2)]
        cases = [
            ("two H pairs", 2, H(0, 1, 0, 1)),
            ("two H triples", 2, H(0, 1, 0, 1, 0, 1)),
            ("offset and nonlinear output", 5,
             H(0, 1) + [('Z', 0)] + H(0, 1, 2, 3, 4) + [('CCZ', 2, 3, 4)] + H(4)),
            ("cubic rank three", 3, H(0, 1, 2, 0, 1) + ccz + H(2)),
            ("phase sandwich", 3, H(0, 1, 2) + ccz + H(0, 1, 2)),
        ]
        tally = Counter()
        for name, wires, gates in cases:
            tally.update(check(name, extract_real_history(wires, gates)))
        self.assertEqual(tally['candidates'], 388912)
        self.assertEqual([tally[i] for i in (1, 2, 3)], [58, 42, 8])
        control = check("contracted block", rank_three_block_family(1), raw=False)
        self.assertEqual([control[i] for i in (1, 2, 3)], [0, 0, 1])

    def test_criterion_against_every_subspace(self):
        rng = random.Random(468)
        for n in range(5):
            V = range(1 << n)
            for _ in range(40):
                f = BooleanPolynomial(n, [i for i in V if i.bit_count() <= 3 and rng.getrandbits(1)])
                h = History(f, tuple(rng.choice(V) for _ in range(rng.randrange(n + 1))))
                kernel = frozenset(x for x in V if h.endpoint(x) == h.endpoint(0))
                table = tuple(f(x) for x in V)
                result = mixed_difference_test(h)
                self.assertEqual(result.passed,
                                 all(witness(table, L) for L in subspaces(kernel) if len(L) > 1))
                if result.passed:
                    self.assertEqual(len(result.witnesses), h.kernel.dimension)
                else:
                    U = frozenset(result.obstruction.points())
                    self.assertTrue(len(U) > 1 and U <= kernel)
                    self.assertIsNone(witness(table, U))

    def test_literal_and_contracted_block(self):
        raw, block = literal_block(), rank_three_block_family(1)
        def dimensions(h):
            return h.phase.n, h.kernel.dimension, common_cubic_radical(h.phase).dimension
        self.assertEqual(dimensions(raw), (16, 13, 9))
        self.assertEqual(dimensions(block), (6, 3, 0))
        self.assertEqual(mixed_difference_test(block).obstruction, block.kernel)
        with self.assertRaises(ValueError):
            reduce_chronological(block)
        with self.assertRaises(ValueError):
            factor_affine_certificate(block, reduce_separated_blocks(block).certificates[0])
        with self.assertRaises(ValueError):
            factor_affine_certificate(raw, AffineCertificate((0,) * raw.phase.n))
        for h, result, ranks in [(raw, reduce_chronological(raw), [1] * 8),
                                 (block, reduce_separated_blocks(block), [3])]:
            self.assertEqual([step.rank for step in result.reductions], ranks)
            self.assertEqual(apply_sequence(h, result.certificates), result)
            self.assertEqual(dimensions(result.history), (0, 0, 0))
            self.assertEqual((result.history.endpoint(0), result.history.phase(0)), (0, 0))
        # Compare all eight amplitudes independently at the original normalizations.
        def signed_counts(h):
            counts = [0] * 8
            for x in range(1 << h.phase.n):
                counts[h.endpoint(x)] += (-1) ** h.phase(x)
            return counts
        self.assertEqual(signed_counts(raw), [256] + [0] * 7)
        self.assertEqual(signed_counts(block), [8] + [0] * 7)

    def test_terminal_graphs(self):
        for copies in (1, 2, 4):
            gates = []
            for i in range(0, 3 * copies, 3):
                gates += H(i, i + 1, i + 2) + [('CCZ', i, i + 1, i + 2)] + H(i)
            h = extract_real_history(3 * copies, gates)
            self.assertEqual(h.kernel.dimension, copies)
            self.assertEqual(reduce_chronological(h).history, h)

        # Same output state, different terminal classes. The endpoint fixes
        # x,y,z,w, so an affine relabeling can only add an affine form to a.
        gates = H(0, 1, 2, 3) + [('CCZ', 0, 1, 2)] + H(0)
        left = extract_real_history(4, gates)
        right = extract_real_history(4, gates + [('CZ', 0, 3), ('CCZ', 0, 1, 3)])
        self.assertEqual(left.endpoint_rows, right.endpoint_rows)
        self.assertEqual(left.kernel.basis, (1,))
        def sums(h):
            self.assertEqual(reduce_chronological(h).history, h)
            return [sum((-1) ** h.phase(u) for u in range(32) if h.endpoint(u) == y)
                    for y in range(16)]
        self.assertEqual(sums(left), sums(right))
        for mask in range(16):
            for offset in (0, 1):
                self.assertTrue(any(
                    left.phase(u ^ ((left.endpoint(u) & mask).bit_count() % 2) ^ offset)
                    != right.phase(u) for u in range(32)))


if __name__ == "__main__":
    unittest.main()
