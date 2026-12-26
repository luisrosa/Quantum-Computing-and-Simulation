"""Check M1's error formula by grouping exact signs in each joint output."""
from collections import Counter
from itertools import combinations, product

from check_graph import spaces, span


def dot(x, y):
    return (x & y).bit_count() % 2


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cases = nonorthogonal_support = 0
    for d in range(1, 4):
        # Each hidden bit k_i couples to a separate endpoint z_i.
        # This guarantees balance. Add any off-diagonal quadratic q(k).
        cube = range(1 << d)
        subspaces = list(spaces(d))
        monomials = [(1 << i) | (1 << j) for i, j in combinations(range(d), 2)]
        for coeffs in product((0, 1), repeat=len(monomials)):
            q = [sum(c for c, m in zip(coeffs, monomials) if k & m == m) % 2 for k in cube]
            for directions in subspaces:
                space = span(directions)
                # On a totally isotropic space the phase is affine on each coset.
                # Cancel along its basis directions in succession.
                if any(q[u ^ v] ^ q[u] ^ q[v] for u, v in combinations(directions, 2)):
                    continue
                retained = {(k, z) for k, z in product(cube, repeat=2)
                            if all(q[k ^ u] ^ q[k] == dot(u, z) for u in directions)}
                assert len(retained) * len(space) == 1 << (2*d)
                for rows in subspaces:
                    labels = [tuple(dot(row, k) for row in rows) for k in cube]
                    keep, drop = Counter(), Counter()
                    for k, z in product(cube, repeat=2):
                        table = keep if (k, z) in retained else drop
                        table[z, labels[k]] += (-1)**(q[k] ^ dot(k, z))
                    gap_denominator = len({labels[k] for k in space})
                    norm = 1 << (2*d)
                    assert sum(x*x for x in keep.values()) * gap_denominator == norm
                    assert sum(x*x for x in drop.values()) * gap_denominator == norm*(gap_denominator-1)
                    assert sum(x*drop[key] for key, x in keep.items()) == 0
                    nonorthogonal_support += any(x*drop[key] for key, x in keep.items())
                    cases += 1
    print(f'{cases} quotient and record combinations through three hidden bits.')
    print(f'{nonorthogonal_support} had overlapping joint support and zero inner product.')


if __name__ == '__main__':
    main()
