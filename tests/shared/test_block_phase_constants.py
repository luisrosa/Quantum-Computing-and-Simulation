"""Independent finite regression for centered block-phase radical weights.

The factored-weight theorem permits constants in individual quadratic blocks,
even when those constants cancel in the total phase. Squared block sums must
therefore test q(v)+q(0), not q(v), on the polar radical.

This diagnostic uses exhaustive sums and polarization from function values; it
does not import the production Gauss-sum routines. It is a finite check, not a
proof of the general theorem. Run directly from the PvBQP directory:

    python tests/shared/test_block_phase_constants.py
"""
from fractions import Fraction
from itertools import combinations
import json


def phase(monomials, point):
    """Boolean ANF; monomial mask zero denotes the constant one."""
    return sum((point & monomial) == monomial for monomial in monomials) % 2


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def direct_squared_weight(monomials, n):
    total = sum(1 - 2 * phase(monomials, point) for point in range(1 << n))
    return Fraction(total * total, 1 << n)


def radical_weight(monomials, n, *, center=True):
    at_zero = phase(monomials, 0)
    rows = []
    for i in range(n):
        row = 0
        for j in range(n):
            polar = (phase(monomials, (1 << i) ^ (1 << j))
                     ^ phase(monomials, 1 << i)
                     ^ phase(monomials, 1 << j) ^ at_zero)
            row |= polar << j
        rows.append(row)
    radical = [v for v in range(1 << n)
               if all((v & row).bit_count() % 2 == 0 for row in rows)]
    required_value = at_zero if center else 0
    compatible = all(phase(monomials, v) == required_value for v in radical)
    return (1 << (n - binary_rank(rows))) if compatible else 0


def run():
    counts = []
    for n in range(5):
        monomials = ([0] + [1 << i for i in range(n)]
                     + [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)])
        checked = 0
        for coefficients in range(1 << len(monomials)):
            q = tuple(m for i, m in enumerate(monomials) if coefficients >> i & 1)
            assert direct_squared_weight(q, n) == radical_weight(q, n)
            checked += 1
        counts.append({"variables": n, "quadratics_checked": checked})
    assert sum(item["quadratics_checked"] for item in counts) == 2198

    # Two wires each undergo HH on input 00. Their path phase is k1*z1+k2*z2.
    # The valid decomposition (k1*z1+1)+(k2*z2+1) has nonzero block constants.
    endpoints = []
    for z in range(4):
        global_phase = tuple(1 << j for j in range(2) if z >> j & 1)
        block_phases = [((0, 1) if z >> j & 1 else (0,)) for j in range(2)]
        direct = direct_squared_weight(global_phase, 2)
        corrected = radical_weight(block_phases[0], 1) * radical_weight(block_phases[1], 1)
        old = (radical_weight(block_phases[0], 1, center=False)
               * radical_weight(block_phases[1], 1, center=False))
        assert direct == corrected == (4 if z == 0 else 0)
        assert old == 0
        endpoints.append({"endpoint": z, "direct_weight": str(direct),
                          "centered_weight": corrected, "old_uncentered_weight": old,
                          "probability": str(direct / 4)})
    assert sum(Fraction(item["probability"]) for item in endpoints) == 1
    return {"passed": True, "exhaustive_quadratics": counts,
            "total_quadratics_checked": 2198, "two_wire_hh_regression": endpoints}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
