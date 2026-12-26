"""Exact checks for M6's deterministic squared-bias estimate."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

if __package__:
    from .bias_square import (
        _coordinate_derivatives, _derivative, _directions, _gauss_sum,
        estimate_square,
    )
else:
    from bias_square import (
        _coordinate_derivatives, _derivative, _directions, _gauss_sum,
        estimate_square,
    )


def sign(bit):
    return -1 if bit else 1


def check_directions():
    # Independent characterization: for parity mask c the signed average
    # equals the fraction of field roots of the binary polynomial c(X).
    # In particular c=X has one root, and X**q+X vanishes everywhere.
    checked = 0
    for degree in range(1, 6):
        q = 1 << degree
        directions = Counter(_directions(7, degree))
        assert sum(directions.values()) == q * q
        assert all(0 <= h < 128 for h in directions)
        for c in range(1, 128):
            total = sum(count * sign((c & h).bit_count() % 2)
                        for h, count in directions.items())
            assert total % q == 0
            assert 0 <= total <= q * (c.bit_length() - 1)
            if c == 1:
                assert total == 0
            if c == 2:
                assert total == q
            if c == (1 << q) | 2:
                assert total == q * q
            checked += 1
    return checked


def check_derivatives(table):
    r = len(table).bit_length() - 1
    derivatives = _coordinate_derivatives(r, table.__getitem__)
    for h in range(len(table)):
        constant, linear, rows = _derivative(derivatives, h)
        direct = 0
        for x, val in enumerate(table):
            expected = val ^ table[x ^ h]
            direct += sign(expected)
            # Reconstruct each sign from the strict lower triangle.
            pairs = sum((x & row & ((1 << j) - 1)).bit_count()
                        for j, row in enumerate(rows) if x & (1 << j))
            assert (constant + (linear & x).bit_count() + pairs) % 2 == expected
        assert _gauss_sum(constant, linear, rows) == direct
    return len(table)


def check_estimate(table, eta):
    r = len(table).bit_length() - 1
    calls = []

    def evaluate(x):
        calls.append(x)
        return table[x]

    approx = estimate_square(r, evaluate, eta)
    exact = Fraction(sum(map(sign, table)), len(table)) ** 2
    assert isinstance(approx, Fraction)
    assert exact <= approx <= min(1, exact + eta)
    assert len(calls) == len(set(calls)) == sum(comb(r, i) for i in range(4))
    assert all(x.bit_count() <= 3 for x in calls)


def main():
    if not __debug__:
        raise SystemExit("enable assertions to run the checks")
    masks = check_directions()
    derivatives = estimates = 0
    # Every Boolean function on <=3 bits is cubic or lower.
    for r in range(4):
        for table in product((0, 1), repeat=1 << r):
            derivatives += check_derivatives(table)
            check_estimate(table, Fraction(1, 2))
            estimates += 1

    # Mix three input coordinates with the others by invertible shears.
    def mixed(x):
        a, b, c, d, e, f = ((x >> j) & 1 for j in range(6))
        return ((a ^ d) & (b ^ e) & (c ^ f)) ^ (a & b) ^ e ^ 1

    table = tuple(mixed(x) for x in range(64))
    derivatives += check_derivatives(table)
    for eta in (Fraction(5, 8), Fraction(1, 4), Fraction(1, 10)):
        check_estimate(table, eta)
        estimates += 1

    rng = Random(2606)
    for r in range(4, 9):
        for _ in range(3):
            terms = [m for m in range(1 << r)
                     if m.bit_count() <= 3 and rng.randrange(3) == 0]
            table = tuple(sum((x & m) == m for m in terms) % 2
                          for x in range(1 << r))
            derivatives += check_derivatives(table)
            check_estimate(table, Fraction(1, 3))
            estimates += 1

    # A linear sign of zero bias has derivative (-1)**h_1. Here (r-1)/eta
    # equals eight, so strict inequality requires the next field size, 16.
    assert estimate_square(5, lambda x: (x >> 1) & 1, Fraction(1, 2)) == Fraction(1, 16)
    estimates += 1
    print(f"Squared bias: {masks} parity tests, {derivatives} derivatives, "
          f"{estimates} estimates verified.")


if __name__ == "__main__":
    main()
