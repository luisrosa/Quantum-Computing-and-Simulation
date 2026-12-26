"""Independent checks of M2B, Theorem 5.1 and Corollary 5.2.

Run with Python 3.10+ from the root of the repository.
No third-party packages required.
All matrices with 1 to 3 rows and 1 to 3 columns are tested. A larger even
parity instance tests the small-value certificate with a physical circuit.
"""

from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
root = Path.cwd()
if not (root / 'code/weighted_quadratic/pauli.py').is_file():
    raise SystemExit('Run this from the root of Quantum-Computing-and-Simulation.')
if not __debug__:
    raise SystemExit('Run Python with assertions enabled.')
sys.path.insert(0, str(root / 'code/weighted_quadratic'))

from algebra import LAMBDA, ONE, rank
from algorithms import full_fourier
from pauli import Pauli, extract_pauli, grouped_closure, specialized_packing


def encoded_circuit(rows, d):
    s = len(rows)
    n = s + d
    axes = [Pauli.canonical(n, 1 << i, 0) for i in range(n)]
    for j in range(d):
        z_mask = sum(((row >> j) & 1) << i for i, row in enumerate(rows))
        axes.append(Pauli.canonical(n, 1 << (s + j), z_mask, sign=-1))
    target = Pauli.canonical(n, 0, ((1 << d) - 1) << s)
    return grouped_closure(extract_pauli(tuple(axes), target, 0))


def direct_state_vector(rows, d):
    """Apply the physical rotations by updating amplitudes directly.

    Early qubits occupy the s low bits, late qubits the d high bits.
    This calculation uses no Pauli path or grouped-contraction routines.
    """
    s = len(rows)
    n = s + d
    psi = [0j] * (1 << n)
    psi[0] = 1 + 0j
    c = math.cos(math.pi / 8)
    t = -1j * math.sin(math.pi / 8)
    for i in range(n):
        psi = [c * z + t * psi[v ^ (1 << i)] for v, z in enumerate(psi)]
    for j in range(d):
        # The signed axis is minus X on late qubit j times the selected early Zs.
        def axis_sign(v):
            exponent = sum((v >> i) & 1 for i in range(s) if (rows[i] >> j) & 1)
            return -1 if exponent % 2 == 0 else 1
        psi = [c * z + axis_sign(v) * t * psi[v ^ (1 << (s + j))]
               for v, z in enumerate(psi)]
    assert abs(sum(abs(z)**2 for z in psi) - 1) < 1e-12
    return math.fsum((-1)**((v >> s).bit_count()) * abs(z)**2
                     for v, z in enumerate(psi))


def exact_average(rows, d):
    """Enumerate y and compute the mean of 2^(-|My|/2) in Q(sqrt(2))."""
    weights = [LAMBDA**j for j in range(len(rows) + 1)]
    return sum(weights[sum((row & y).bit_count() & 1 for row in rows)]
               for y in range(1 << d)) / (1 << d)


def main():
    tested, largest_difference = 0, 0.0
    for s, d in product(range(1, 4), repeat=2):
        for rows in product(range(1 << d), repeat=s):
            g = encoded_circuit(rows, d)
            assert not g.impossible and not g.planes
            assert g.phase.n == d and g.h0 == 2 * d
            assert all(g.phase(y) == 0 for y in range(1 << d))
            result = specialized_packing(g, p=2)
            exact = exact_average(rows, d)
            assert result.exact and result.value == exact
            difference = abs(direct_state_vector(rows, d) - exact.to_complex())
            assert difference < 1e-12
            largest_difference = max(difference, largest_difference)
            tested += 1

    d = 6
    rows = tuple(1 << i for i in range(d)) + ((1 << d) - 1,)
    g = encoded_circuit(rows, d)
    dual = full_fourier(g.weighted())
    free = dual.phase.n - rank(dual.constraints)
    assert free == 1
    exact = exact_average(rows, d)
    assert exact == ((ONE + LAMBDA)**(d + 1) + (ONE - LAMBDA)**(d + 1)) / (1 << (d + 1))
    assert abs(direct_state_vector(rows, d) - exact.to_complex()) < 1e-12
    lo = specialized_packing(g, p=1)
    hi = specialized_packing(g, p=2)
    assert not lo.exact and lo.value == 0 and lo.error_bound == F(1, 2)
    assert exact.abs_le(F(1, 3)) and not exact.abs_le(F(1, 4))
    assert hi.exact and hi.value == exact
    # Removing the last row gives M=I_6 and an expectation exceeding 1/3.
    identity = encoded_circuit(rows[:-1], d)
    promise_exact = exact_average(rows[:-1], d)
    assert promise_exact == ((ONE + LAMBDA) / 2)**d
    assert abs(direct_state_vector(rows[:-1], d) - promise_exact.to_complex()) < 1e-12
    assert not promise_exact.abs_le(F(1, 3))
    promise_lo = specialized_packing(identity, p=1)
    promise_hi = specialized_packing(identity, p=2)
    assert not promise_lo.exact and promise_lo.value == 0
    assert promise_exact.abs_le(promise_lo.error_bound)
    assert promise_hi.exact and promise_hi.value == promise_exact

    print(json.dumps({
        'all_small_matrices_tested': tested,
        'largest_small_matrix_state_vector_error': largest_difference,
        'identity_matrix_family': {
            'qubits': 2 * d, 'matrix_size': d,
            'p_1_error_bound': str(promise_lo.error_bound),
            'p_2_exact': repr(promise_hi.value),
            'p_2_approximate_value': promise_hi.value.to_complex().real},
        'even_parity_family': {
            'qubits': len(rows) + d, 'columns': d, 'rows': len(rows),
            'deficit': max(0, g.phase.n - g.h0 // 2),
            'compatible_fourier_words': 1 << free,
            'p_1_zero_certificate': lo.certificate, 'p_1_error_bound': str(lo.error_bound),
            'p_2_exact': repr(hi.value), 'p_2_approximate_value': hi.value.to_complex().real,
            'p_2_gauss_slices': hi.stats['gauss_slices']},
    }, indent=2))


if __name__ == '__main__':
    main()
