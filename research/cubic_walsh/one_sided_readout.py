"""M6 Theorem 5. Recover a signed overlap on a promised graph pair.

The rank test and the single-centroid method take a width, a *left* ANF as
a set of integer monomial masks, and one bit (the right constant). A third
implementation computes the same subspaces by decomposing the two cubic
tensors separately. All assume membership in the corresponding family.
An answer is no certificate of membership.
"""

from dataclasses import dataclass
from itertools import combinations

if __package__:
    from .hidden_layout import (basis, indices, kernel, linear_combination,
                                projections, standard, tensor, triple, value)
else:
    from hidden_layout import (basis, indices, kernel, linear_combination,
                               projections, standard, tensor, triple, value)


@dataclass(frozen=True)
class Result:
    sign: int
    witness: int
    long_space: tuple[int, ...]
    probes: tuple[int, ...]


def _restrict(vectors, rows):
    """Intersect the span of an independent list with binary homogeneous tests."""
    equations = (sum(((x & row).bit_count() & 1) << j for j, x in enumerate(vectors))
                 for row in rows)
    return tuple(linear_combination(vectors, x) for x in kernel(equations, len(vectors)))


def _solve(rows):
    """One solution of binary equations encoded by (mask << 1) | rhs."""
    out = 0
    for row in sorted(basis(rows), key=int.bit_length):
        if row == 1:
            raise ValueError("inconsistent shift equations")
        if ((row & out).bit_count() ^ row) & 1:
            out |= 1 << (row.bit_length() - 1)
    return out >> 1


def _read(f, right_constant, long_space, probes):
    if right_constant not in (0, 1):
        raise ValueError("right constant must be a bit")
    rhs = [value(f, s) ^ value(f, 0) for s in probes]
    fx = [value(f, x) for x in long_space]
    rows = []
    for s, bit in zip(probes, rhs):
        coeff = sum((value(f, x ^ s) ^ fx[j] ^ bit) << j
                    for j, x in enumerate(long_space))
        rows.append((coeff << 1) | bit)
    witness = linear_combination(long_space, _solve(rows))
    answer = (-1) ** (value(f, witness) ^ right_constant)
    return Result(answer, witness, long_space, probes)


def _polar_radical(f, S):
    """The quadratic polar restricted to S removes unused long directions."""
    f0 = value(f, 0)
    fs = [value(f, x) for x in S]
    polar = (sum((value(f, x ^ y) ^ fs[j] ^ fs[k] ^ f0) << j
                 for j, x in enumerate(S)) for k, y in enumerate(S))
    return tuple(linear_combination(S, z) for z in kernel(polar, len(S)))


def readout(n, f, right_constant=0):
    """Use only f and g(0). No graph, coordinate map or shift is supplied."""
    if n < 9 or n % 4 != 1:
        raise ValueError("expected n=2r+1 with even r>=4")
    r = (n - 1) // 2
    T = tensor(n, f)
    switch = sum(1 << j for j, rows in enumerate(T) if len(basis(rows)) >= r)
    if not switch:
        raise ValueError("missing switch")
    H = tuple(kernel((switch,), n))

    def contraction(x, y):
        covector = 0
        for j in indices(x):
            covector ^= linear_combination(T[j], y)
        return covector

    # S = rad(T|H). The h=0 hyperplane makes the whole b register radical.
    S = _restrict(H, (contraction(x, y) for x, y in combinations(H, 2)))
    long_space = _restrict(H, (contraction(x, y) for x in S for y in standard(n)))
    if len(long_space) != r:
        raise ValueError("unexpected long-register dimension")

    return _read(f, right_constant, long_space, _polar_radical(f, S))


def _recover(n, T):
    """Preimages of the complementary summands and of the switch."""
    if n < 9 or n % 4 != 1:
        raise ValueError("expected n=2r+1 with even r>=4")
    radical = tuple(kernel((z for row in T for z in row), n))
    complement = basis(radical + standard(n))[len(radical):]
    quotient = [[sum(triple(T, x, y, z) << j for j, z in enumerate(complement))
                 for y in complement] for x in complement]
    blocks = sorted((basis(E) for E in projections(quotient)), key=len, reverse=True)
    if not blocks or len(blocks[0]) != (n + 1) // 2:
        raise ValueError("expected a unique switch summand of dimension r+1")
    def lift(block):
        return radical + tuple(linear_combination(complement, x) for x in block)

    return lift(sum(blocks[1:], ())), lift(blocks[0])


def single_centroid_readout(n, f, right_constant=0):
    """Use just the left centroid for any radical-invariant P of degree <=3."""
    T = tensor(n, f)
    long_space, W = _recover(n, T)

    def rank_in_switch(x):
        return len(basis(sum(triple(T, x, y, z) << j for j, z in enumerate(W))
                         for y in W))

    # On W, no part of the long third difference survives. At h=0 the
    # contraction rank is <=2 even if the original global threshold fails.
    row = sum(1 << i for i, x in enumerate(W) if rank_in_switch(x) > 2)
    S = tuple(linear_combination(W, z) for z in kernel((row,), len(W)))
    return _read(f, right_constant, long_space, _polar_radical(f, S))


def centroid_readout(n, f, g):
    """Independent comparison using both cubic tensors, with no rank threshold."""
    long_space, _ = _recover(n, tensor(n, f))
    _, right_switch = _recover(n, tensor(n, g))
    probes = tuple(kernel(right_switch, n))
    return _read(f, value(g, 0), long_space, probes)
