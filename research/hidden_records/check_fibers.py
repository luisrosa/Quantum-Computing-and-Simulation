"""Check the two-hidden-bit, two-endpoint-bit record tests with exact integers.

Run with Python 3.10 or later. Up to an endpoint-only term, every allowed
phase is k1*a(z) + k2*b(z) + k1*k2*c(z). The first two truth tables are
arbitrary and the third is affine. An omitted endpoint phase conjugates
both reduced matrices by the same diagonal sign matrix.

Each register is represented by a basis of its row space. The direct
calculation groups amplitudes by the recorded label and traces it out.
Entries of the resulting matrix are in units of 1/16.
"""

from itertools import combinations, product


POINTS = range(4)
ROWS = ((), (1,), (2,), (3,), (1, 2))
TOTAL = 16


def dot(x, y):
    return (x & y).bit_count() % 2


def phase(a, b, c):
    """Encode a,b as truth tables and c as coefficients of 1,z1,z2."""
    return tuple(
        (0, u, v, u ^ v ^ dot(c, 1 | (z << 1)))
        for z in POINTS
        for u, v in [((a >> z) & 1, (b >> z) & 1)]
    )


def balanced(q):
    return all(
        sum((-1) ** (row[k] ^ row[k ^ h]) for row in q for k in POINTS) == 0
        for h in (1, 2, 3)
    )


def label(rows, k):
    return sum(dot(a, k) << i for i, a in enumerate(rows))


def reduced_matrix(q, rows):
    amplitudes = [[0] * (1 << len(rows)) for _ in POINTS]
    for z, row in enumerate(q):
        for k, bit in enumerate(row):
            amplitudes[z][label(rows, k)] += (-1) ** bit
    return tuple(
        tuple(sum(x * y for x, y in zip(left, right)) for right in amplitudes)
        for left in amplitudes
    )


def diagonal(matrix):
    return tuple(matrix[z][z] for z in POINTS)


def polar(row, t, h):
    return row[t ^ h] ^ row[t] ^ row[h]


def radical(row):
    return tuple(t for t in POINTS if all(not polar(row, t, h) for h in POINTS))


def phase_coefficients(row, rows):
    """Translate each Walsh twist, then compare its linear and pair terms."""
    shifts = [
        next(t for t in POINTS if all(polar(row, t, h) == dot(a, h) for h in POINTS))
        for a in rows
    ]
    return tuple(row[t] for t in shifts) + tuple(
        polar(row, t, h) for t, h in combinations(shifts, 2)
    )


def check_register(q, original, rows):
    tagged = reduced_matrix(q, rows)
    p, recorded = diagonal(original), diagonal(tagged)
    assert sum(p) == sum(recorded) == TOTAL
    active = [z for z in POINTS if p[z]]
    image_sizes = {
        z: len({label(rows, h) for h in radical(q[z])}) for z in active
    }
    for z in active:
        assert recorded[z] * image_sizes[z] == p[z]
    overlap = sum(p[z] // image_sizes[z] for z in active)
    assert sum(abs(x - y) for x, y in zip(p, recorded)) == 2 * (TOTAL - overlap)
    terminal = all(size == 1 for size in image_sizes.values())
    assert terminal == (p == recorded)
    unchanged = terminal and len({phase_coefficients(q[z], rows) for z in active}) == 1
    assert unchanged == (original == tagged)
    return terminal, unchanged


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    inputs = normalized = valid = cases = same_law = same_state = 0
    for a, b, c in product(range(16), range(16), range(8)):
        inputs += 1
        q = phase(a, b, c)
        original = reduced_matrix(q, ())
        normalized += sum(diagonal(original)) == TOTAL
        if not balanced(q):
            continue
        valid += 1
        for rows in ROWS:
            terminal, unchanged = check_register(q, original, rows)
            cases += 1
            same_law += terminal
            same_state += unchanged
    assert (inputs, normalized, valid) == (2048, 364, 280)
    assert (cases, same_law, same_state) == (1400, 1304, 380)
    print(f"{inputs} phases, {normalized} normalized, {valid} balanced.")
    print(f"{cases} TV and state checks, {same_law} unchanged laws, {same_state} unchanged states.")

    # k2*(1 + z1*z2) has unit mass but fails translation balance.
    q = phase(0, 7, 0)
    assert not balanced(q)
    assert diagonal(reduced_matrix(q, ())) == (0, 0, 0, 16)
    assert diagonal(reduced_matrix(q, (1,))) == (0, 0, 0, 8)
    print("Normalized-only example verified. Recording k1 changes total mass from 1 to 1/2.")


if __name__ == "__main__":
    main()
