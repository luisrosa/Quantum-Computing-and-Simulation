"""Exact one-sided Forrelation for M7, Section 7 and Appendix A.

The input promises a path pair in unknown dual *linear* bases with
independent output constants. Only the left ANF and the right constant
are supplied. The structural checks below cannot certify this promise.
All computations are over F_2 except the final dyadic probability.
"""
from fractions import Fraction
from itertools import product

if __package__:
    from .hidden_layout import basis, kernel, linear_combination, projections, tensor, value
else:
    from hidden_layout import basis, kernel, linear_combination, projections, tensor, value


def _symplectic_pairs(directions, polar):
    """Split the polar into orthogonal hyperbolic planes by binary elimination."""
    pending = list(directions)
    while pending:
        x = pending.pop()
        y = next((v for v in pending if polar(x, v)), None)
        if y is None:
            raise ValueError("degenerate control polar")
        pending.remove(y)
        yield x, y
        pending = [z ^ (x if polar(y, z) else 0) ^ (y if polar(x, z) else 0)
                   for z in pending]


def path_magnitude(m):
    """Four states indexed by (previous even bit, its independent copy).

    Each step counts all 16 ways of choosing two odd bits and two next
    even bits. Divide only at the end. Counts have O(m) bits.
    """
    if not isinstance(m, int) or m < 1:
        raise ValueError("a path needs at least one pair of edges")
    pairs = tuple(product(range(2), repeat=2))
    counts = {p: 1 for p in pairs}
    for _ in range(m):
        counts = {(u, v): sum(count * ((x == y) + (u == v) +
                                        (x == v == 0) + (y == u == 0))
                              for (x, y), count in counts.items())
                  for u, v in pairs}
    collision = Fraction(sum(counts.values()), 1 << (4*m + 2))
    return Fraction(3, 8) + Fraction(1, 1 << (m+2)) + collision / 2


def path_overlap(n, left, right_constant):
    """Return the signed overlap as a Fraction on the promised family.

    left is a set of squarefree monomial masks in n bits (mask 0 for 1).
    No original coordinates, shift or nonconstant right terms are read.
    """
    if not isinstance(n, int) or n < 8 or (n-2) % 6:
        raise ValueError("expected n=6m+2 with m positive")
    if right_constant not in (0, 1):
        raise ValueError("the right constant must be a bit")
    m = (n-2)//6
    spaces = sorted((basis(E) for E in projections(tensor(n, left))), key=len)
    if [len(U) for U in spaces] != [2*m+1, 4*m+1]:
        raise ValueError("unexpected primitive dimensions")
    A, U = spaces

    def f(x):
        return value(left, x)

    f0 = f(0)

    def polar(x, y):
        return f(x ^ y) ^ f(x) ^ f(y) ^ f0

    # The mixed differences are bilinear on A x U. Their right kernel K
    # consists of controls. On every coset of K the quadratic part is fixed.
    matrix = [sum(polar(a, u) << j for j, u in enumerate(U)) for a in A]
    K = [linear_combination(U, mask) for mask in kernel(matrix, len(U))]
    if len(K) != 2*m:
        raise ValueError("unexpected control dimension")
    pairs = tuple(_symplectic_pairs(K, polar))

    def character(u):
        # On one plane sum (-1)^(xy+px+qy) = 2(-1)^(pq).
        fu = f(u)
        bit = fu ^ f0
        for x, y in pairs:
            bit ^= (f(u ^ x) ^ fu) & (f(u ^ y) ^ fu)
        return bit

    # Homogenize B(a,u)=character(u) with one final coordinate. Full
    # row rank makes the nonzero solution unique and its last bit one.
    equations = [sum(((row >> j) & 1) << i for i, row in enumerate(matrix))
                 | (character(u) << len(A)) for j, u in enumerate(U)]
    solutions = tuple(kernel(equations, len(A)+1))
    if len(solutions) != 1 or solutions[0] >> len(A) != 1:
        raise ValueError("inconsistent shift tests")
    witness = linear_combination(A, solutions[0] ^ (1 << len(A)))
    return (-1)**(f(witness) ^ right_constant) * path_magnitude(m)
