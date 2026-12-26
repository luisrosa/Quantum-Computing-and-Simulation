"""Deterministic additive estimation of the squared bias of a binary cubic.

The input is a point evaluator for a promised polynomial of degree at most
three. Each argument is an integer mask in the supplied coordinate order.
An eta-biased set of directions suffices since the normalized autocorrelation
has nonnegative Fourier coefficients of total mass one. The inner averages
are signed quadratic Gauss sums in counting measure, normalized only once.
"""

from collections.abc import Callable
from fractions import Fraction
from itertools import combinations


def _modulus(degree):
    """Find a monic irreducible polynomial over F2 by trial division.

    A reducible monic polynomial of nonzero constant term has a monic
    divisor with nonzero constant term of degree at most half its degree.
    Even this search is polynomial in the field size 2**degree.
    """
    for candidate in range((1 << degree) + 1, 1 << (degree + 1), 2):
        for divisor in range(3, 1 << (degree // 2 + 1), 2):
            remainder = candidate
            while remainder.bit_length() >= divisor.bit_length():
                shift = remainder.bit_length() - divisor.bit_length()
                remainder ^= divisor << shift
            if not remainder:
                break
        else:
            return candidate
    raise ArithmeticError("no irreducible polynomial found")


def _multiply(x, y, modulus):
    top = 1 << (modulus.bit_length() - 1)
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & top:
            x ^= modulus
        y >>= 1
    return result


def _directions(r, degree):
    """Yield all q**2 directions h_j = lambda(b*a**j), with multiplicity.

    Lambda takes the constant coefficient in the polynomial basis. For
    each a, build the binary linear map in b on basis vectors. Iterating b
    in reflected Gray order then requires one XOR per noninitial direction.
    """
    modulus = _modulus(degree)
    q = 1 << degree
    for a in range(q):
        images = []
        for i in range(degree):
            product = 1 << i
            h = 0
            for j in range(r):
                h |= (product & 1) << j
                product = _multiply(product, a, modulus)
            images.append(h)
        h = 0
        yield h
        for i in range(1, q):
            h ^= images[(i & -i).bit_length() - 1]
            yield h


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _coordinate_derivatives(r, p):
    """Interpolate each quadratic D_i p from samples of p of weight <= 3.

    A quadratic is stored as a constant, a linear mask and the rows of
    its alternating polarization. Each off-diagonal pair occurs once in
    the polynomial even though it appears twice in the polarization.
    """
    values = {}
    for weight in range(min(3, r) + 1):
        for bits in combinations(range(r), weight):
            x = sum(1 << i for i in bits)
            y = p(x)
            if y not in (0, 1):
                raise ValueError("the evaluator must return a bit")
            values[x] = int(y)

    derivatives = []
    for i in range(r):
        flip = 1 << i
        constant = values[flip] ^ values[0]
        linear = [values[flip ^ (1 << j)] ^ values[1 << j] ^ constant
                  for j in range(r)]
        rows = [0] * r
        for j, k in combinations(range(r), 2):
            x = (1 << j) | (1 << k)
            if values[flip ^ x] ^ values[x] ^ constant ^ linear[j] ^ linear[k]:
                rows[j] |= 1 << k
                rows[k] |= 1 << j
        derivatives.append((constant, sum(v << j for j, v in enumerate(linear)),
                            tuple(rows)))
    return tuple(derivatives)


def _derivative(derivatives, h):
    """Use D_(s+e_i) p(x) = D_s p(x) + D_i p(x+s)."""
    offset = constant = linear = 0
    rows = [0] * len(derivatives)
    for i in _indices(h):
        c, l, polar = derivatives[i]
        constant ^= c ^ ((l & offset).bit_count() & 1)
        linear ^= l
        # Translation adds B_i(offset, x) and the quadratic part at offset.
        for j in _indices(offset):
            linear ^= polar[j]
            lower = offset & ((1 << j) - 1)
            constant ^= (polar[j] & lower).bit_count() & 1
        for j, row in enumerate(polar):
            rows[j] ^= row
        offset |= 1 << i
    return constant, linear, tuple(rows)


def _gauss_sum(constant, linear, polar):
    """Sum a signed quadratic exactly, retaining its constant and radical."""
    rows = list(polar)
    r = len(rows)
    active = (1 << r) - 1
    exponent = r
    for i in range(r):
        if not (active >> i) & 1:
            continue
        neighbors = rows[i] & active
        if not neighbors:
            if (linear >> i) & 1:
                return 0
            active ^= 1 << i
            continue
        j = (neighbors & -neighbors).bit_length() - 1
        active ^= (1 << i) | (1 << j)
        # Summing xy + (a + A.z)x + (b + B.z)y gives twice the
        # sign of (a + A.z)(b + B.z). Equal-index products are linear.
        a, b = (linear >> i) & 1, (linear >> j) & 1
        A, B = rows[i] & active, rows[j] & active
        constant ^= a & b
        linear ^= (A & B) ^ (B if a else 0) ^ (A if b else 0)
        for k in _indices(A):
            rows[k] ^= B
        for k in _indices(B):
            rows[k] ^= A
        exponent -= 1
    return (-1 if constant else 1) << exponent


def direction_degree(r, eta):
    """Return log2(q) for the small-bias construction at positive width."""
    floor = (r - 1) * eta.denominator // eta.numerator
    return max(1, floor.bit_length())


def estimate_square(r: int, p: Callable[[int], int], eta: Fraction) -> Fraction:
    """Estimate (2**(-r) sum_x (-1)**p(x))**2 to additive error eta.

    The degree-three promise is required and is not tested. Use the least
    power q of two with q >= 2 and q > (r-1)/eta. The algorithm evaluates p
    only at addresses of weight at most three and streams q**2 exact sums.
    Each nonzero parity has nonnegative bias (a fraction of field roots),
    so this estimate is an upper bound on the true squared bias.
    """
    if type(r) is not int or r < 0:
        raise ValueError("r must be a nonnegative integer")
    if not isinstance(eta, Fraction) or not 0 < eta < 1:
        raise ValueError("eta must be a Fraction strictly between 0 and 1")
    derivatives = _coordinate_derivatives(r, p)
    if r == 0:
        return Fraction(1)
    degree = direction_degree(r, eta)
    total = sum(_gauss_sum(*_derivative(derivatives, h))
                for h in _directions(r, degree))
    return Fraction(total, 1 << (r + 2 * degree))
