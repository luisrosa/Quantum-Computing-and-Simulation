"""Estimate the operational trace distance with two independent ticket samples.

See records.pdf for the bound. Only the last singular-value calculation
uses floating point. This is a numerical experiment, not verified arithmetic.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import sqrt
from pathlib import Path
from random import Random
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'code/controlled_contraction'))
from controlled_output_law import compile_fiber_law
from controlled_constraints import independent_vectors
from record_test import matrix_entry, test_record


def augmented_law(law, rows, **caps):
    """Give the register a final Walsh readout. Its lower b bits are z."""
    d, b = law.hidden_bits, law.endpoint_bits
    extra = {(1 << i) | (1 << (d+b+j)) for j, a in enumerate(rows)
             for i in range(d) if (a >> i) & 1}
    return compile_fiber_law(d, b+len(rows), law.phase | extra, **caps)


class Distance:
    """The caller must supply a balanced law. Compilation caps are charged."""

    def __init__(self, law, rows, *, assume_balanced=False, **caps):
        # Validation and basis construction must see the same rows, even for an iterator.
        rows = tuple(rows)
        status = test_record(law, rows, assume_balanced=assume_balanced)
        rows = independent_vectors(rows)
        self.original = law
        self.recorded = (law if not status.terminal_tv
                         else augmented_law(law, rows, **caps))
        self.rows = rows

    @lru_cache(maxsize=32768)
    def entry(self, marked, z, w):
        return matrix_entry(self.original, self.rows if marked else (), z, w,
                            assume_balanced=True)

    def mass(self, z):
        return (self.entry(False, z, z)+self.entry(True, z, z))/2

    def draw(self, rng):
        source = self.original if rng.getrandbits(1) else self.recorded
        joint = source.sample_ticket(rng.getrandbits(source.endpoint_bits))
        return joint % (1 << self.original.endpoint_bits)

    def block_norm(self, left, right):
        """Merge identical sampled rows or columns by orthogonal compression."""
        n, m = sum(left.values()), sum(right.values())
        if min(n, m) <= 0:
            raise ValueError("the two sample sizes must both be positive")
        mass = {z: self.mass(z) for z in left.keys() | right.keys()}

        def scaled(i, j):
            diff = self.entry(False, i, j) - self.entry(True, i, j)
            square = (diff*diff/(mass[i]*mass[j])) * Fraction(left[i]*right[j], n*m)
            return (-1 if diff < 0 else 1) * sqrt(float(square))

        block = np.array([[scaled(i, j) for j in right] for i in left])
        return float(np.linalg.svd(block, compute_uv=False)[0])

    def estimate(self, n, rng):
        def batch():
            return Counter(self.draw(rng) for _ in range(n))
        return self.block_norm(batch(), batch())


def check():
    # Small instances exercise unchanged, redistributed and enlarged support.
    from check_fibers import phase, balanced, ROWS, reduced_matrix
    from check_compiler import anf
    rng = Random(619)
    worst_ratio = 0
    tested = enlarged = 0
    for a, b, c in [(0, 0, 1), (10, 12, 0), (0, 10, 1), (10, 12, 2)] + [
            (rng.randrange(16), rng.randrange(16), rng.randrange(8)) for _ in range(260)]:
        q = phase(a, b, c)
        if not balanced(q):
            continue
        law = compile_fiber_law(2, 2, anf(q))
        x = np.array(reduced_matrix(q, ()))
        for rows in ROWS:
            y = np.array(reduced_matrix(q, rows))
            estimate = Distance(law, iter(rows), assume_balanced=True)
            expected = np.linalg.svd((x-y)/16, compute_uv=False).sum()/2
            mass = Counter({i: int(x[i, i]+y[i, i]) for i in range(4)
                            if x[i, i]+y[i, i]})
            assert all(estimate.mass(i) == Fraction(mass[i], 32) for i in range(4))
            assert abs(estimate.block_norm(mass, mass)-expected) < 1e-11
            # Independently test every ticket of the chosen second proposal.
            marked = estimate.recorded
            tickets = Counter(marked.sample_ticket(i) % 4 for i in range(1 << marked.endpoint_bits))
            for i in range(4):
                assert Fraction(tickets[i], 1 << marked.endpoint_bits) == Fraction(int(y[i, i]), 16)
            enlarged += any(x[i, i] == 0 < y[i, i] for i in range(4))
            tested += 1
            # Exact expectation over all n=1 draws, independent row and column.
            mse = sum(float(estimate.mass(i)*estimate.mass(j)) *
                      (estimate.block_norm({i: 1}, {j: 1}) - expected)**2
                      for i in mass for j in mass)
            worst_ratio = max(worst_ratio, mse/32)
    assert tested > 100 and enlarged and worst_ratio < 1
    print(f"Trace distance agrees with dense spectra on {tested} cases ({enlarged} with new support).")
    # Partial marking on the uniform output of a fixed quadratic pair.
    law = compile_fiber_law(2, 1, frozenset((3, 5)))
    trial = Distance(law, [2], assume_balanced=True)
    assert trial.recorded is law
    repeated = Distance(law, iter([2, 2, 0]), assume_balanced=True)
    assert repeated.rows == trial.rows == (2,)
    assert repeated.entry(True, 0, 1) == trial.entry(True, 0, 1) == 0
    n = 1024
    sample = [trial.estimate(n, rng) for _ in range(32)]
    mse = sum((x-0.5)**2 for x in sample) / len(sample)
    assert mse < 32/n
    print(f"32 independent pairs of {n}-ticket batches. True distance 1/2, observed RMSE {sqrt(mse):.6f}.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check()
