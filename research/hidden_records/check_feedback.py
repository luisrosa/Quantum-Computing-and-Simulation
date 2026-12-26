"""Exact finite checks for hidden records, feedback and classical memory.

Run python3 check_feedback.py from this directory. Python 3.10+ suffices.
The circuit calculation keeps computational environment labels throughout.
The memory checks exercise finite examples, not the universal lower bound.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def parity(word):
    return word.bit_count() & 1


def multiply(rows, word):
    return sum(parity(row & word) << j for j, row in enumerate(rows))


def circuit_counts(n, labels, v, s):
    """Three full record laws in units of 1/(4*n**3), where n = 2**m.

    labels[k] = Lk. Sum amplitudes within each environment label, then
    square and discard that label. The observed first bit u_1 = u & 1
    remains part of the reported tail u, so no separate key is needed.
    """
    terminal, feedback, decoded = Counter(), Counter(), Counter()
    for u in range(n):
        amplitudes = Counter()
        for c, k, y in product((0, 1), range(n), range(n)):
            q = labels[k] ^ (v * c)
            phase = (s * c) ^ parity(k & (y ^ (c * u)))
            amplitudes[q, y, c] += (-1) ** phase

        # Interference can populate a control value absent at a given q.
        environments = {q for q, _, _ in amplitudes}
        for q, y, c in product(environments, range(n), (0, 1)):
            key = u, y, c
            a = amplitudes[q, y, c]
            terminal[key] += 2 * a**2
            # Z on u_1 = 1 changes no masses. Otherwise apply H.
            left, right = amplitudes[q, y, 0], amplitudes[q, y, 1]
            interference = left + (-1) ** c * right
            feedback[key] += 2 * a**2 if u & 1 else interference**2
            # Undo y -> y + cu before H on the control.
            decoded[key] += (left + (-1) ** c * amplitudes[q, y ^ u, 1]) ** 2

    for counts in (terminal, feedback, decoded):
        assert sum(counts.values()) == 4 * n**3
    return terminal, feedback, decoded


def tv(a, b):
    return Fraction(sum(abs(a[k] - b[k]) for k in a.keys() | b.keys()),
                    2 * sum(a.values()))


def decoded_prediction(n, rows, v, s):
    """Independently predict the complete decoded law by Walsh labels."""
    predicted = Counter()
    weight = 4 * n**2 // (1 << len(rows))
    for alpha in range(1 << len(rows)):
        y = 0
        for i, row in enumerate(rows):
            if (alpha >> i) & 1:
                y ^= row
        for u in range(n):
            predicted[u, y, s ^ parity(v & alpha)] += weight
    return predicted


def check_circuits():
    cases = 0
    for m, d in product(range(1, 4), range(3)):
        n = 1 << m
        for rows in product(range(n), repeat=d):
            labels = [multiply(rows, k) for k in range(n)]
            for v in range(1 << d):
                first = circuit_counts(n, labels, v, 0)
                second = circuit_counts(n, labels, v, 1)
                if v == 0:
                    baseline = first[0]
                assert first[0] == second[0] == baseline
                visible = int(v in labels)
                assert tv(first[1], second[1]) == Fraction(visible, n)
                assert tv(first[2], second[2]) == visible
                for s, laws in enumerate((first, second)):
                    assert laws[2] == decoded_prediction(n, rows, v, s)
                cases += 1
    assert cases == 367
    print(f"Circuits: {cases} choices of (m, L, v), both phases, three joint laws.")


def quadratic(word):
    """Sum the products of consecutive disjoint bit pairs modulo two."""
    return sum((word >> i) & (word >> (i + 1)) & 1
               for i in range(0, word.bit_length(), 2)) % 2


def graph(r, a, s, k=0):
    """One conditional law, ordered by (y, t). k=0 gives the exact target."""
    n = 1 << r
    low = (1 << k) - 1
    high, bit = a >> k, s ^ quadratic(a & low)

    def prediction(y):
        return bit ^ parity(high & (y >> k)) ^ quadratic(y & low)

    return tuple(Fraction(int(t == prediction(y)), n)
                 for y, t in product(range(n), (0, 1)))


def random_law(rng, size):
    weights = [rng.randrange(6) for _ in range(size)]
    if not any(weights):
        weights[rng.randrange(size)] = 1
    return [Fraction(w, sum(weights)) for w in weights]


def check_memory():
    rng = Random(443)
    equalities = trials = 0
    for r in range(5):
        n = 1 << r
        inputs = list(product(range(n), (0, 1)))
        target = [graph(r, a, s) for a, s in inputs]
        for k in range(0, r + 1, 2):
            model = [graph(r, a, s, k) for a, s in inputs]
            errors = {sum(abs(x - y) for x, y in zip(p, q)) / 2
                      for p, q in zip(target, model)}
            epsilon = (1 - Fraction(1, 1 << (k // 2))) / 2
            assert errors == {epsilon}
            assert len(set(model)) == 1 << (r + 1 - k)
            assert len(set(model)) == 2 * n * (1 - 2 * epsilon)**2
            equalities += 1

        for _ in range(12):
            states = rng.randrange(1, 2 * n + 1)
            encoder = [random_law(rng, states) for _ in inputs]
            decoder = [random_law(rng, 2 * n) for _ in range(states)]
            overlap = sum(min(p, sum(x * y for x, y in zip(row, col)))
                          for law, row in zip(target, encoder)
                          for p, col in zip(law, zip(*decoder)))
            mean_tv = 1 - overlap / (2 * n)
            assert states >= 2 * n * max(0, 1 - 2 * mean_tv)**2
            trials += 1
    print(f"Memory: {equalities} equality cases and {trials} seeded stochastic models.")


if __name__ == "__main__":
    check_circuits()
    check_memory()
