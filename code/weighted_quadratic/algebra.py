"""Exact arithmetic for the weighted-quadratic algorithms.

The executable coefficient field is Q(zeta_8), zeta_8^4 = -1.  Binary
vectors/matrix rows are Python integers.  No floating point is used by a
certificate, a phase calculation, or an exact contraction.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from typing import Iterable

if __package__:
    from .certificate_rationals import encode_rational
else:
    from certificate_rationals import encode_rational


def bits(x: int):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def parity(x: int) -> int:
    return x.bit_count() & 1


def xor_sum(xs: Iterable[int]) -> int:
    out = 0
    for x in xs:
        out ^= x
    return out


@dataclass(frozen=True)
class C8:
    """a[0] + a[1] zeta + a[2] zeta^2 + a[3] zeta^3, exactly."""
    a: tuple[F, F, F, F]

    def __init__(self, value=0):
        if isinstance(value, C8):
            aa = value.a
        elif isinstance(value, (tuple, list)):
            if len(value) != 4:
                raise ValueError("Q(zeta_8) coefficients require four rational entries")
            aa = tuple(F(v) for v in value)
        else:
            aa = (F(value), F(0), F(0), F(0))
        object.__setattr__(self, "a", aa)

    def __add__(self, other):
        other = C8(other)
        return C8(tuple(a + b for a, b in zip(self.a, other.a)))

    __radd__ = __add__

    def __neg__(self):
        return C8(tuple(-a for a in self.a))

    def __sub__(self, other):
        return self + -C8(other)

    def __rsub__(self, other):
        return C8(other) + -self

    def __mul__(self, other):
        other = C8(other)
        out = [F(0)] * 4
        for i, a in enumerate(self.a):
            for j, b in enumerate(other.a):
                out[(i + j) % 4] += (-1 if i + j >= 4 else 1) * a * b
        return C8(out)

    __rmul__ = __mul__

    def conjugate(self):
        a, b, c, d = self.a
        return C8((a, -d, -c, -b))

    def norm_squared(self) -> tuple[F, F]:
        """Return a,b such that |self|^2 = a+b sqrt(2)."""
        a, b, c, d = (self * self.conjugate()).a
        assert c == 0 and d == -b
        return a, b

    def inverse(self):
        if not self:
            raise ZeroDivisionError
        a, b = self.norm_squared()
        den = a * a - 2 * b * b
        return self.conjugate() * C8((a / den, -b / den, 0, b / den))

    def __truediv__(self, other):
        return self * C8(other).inverse()

    def __pow__(self, n: int):
        if n < 0:
            return self.inverse() ** (-n)
        out, x = C8(1), self
        while n:
            if n & 1:
                out *= x
            x *= x
            n >>= 1
        return out

    def __bool__(self):
        return any(self.a)

    def __eq__(self, other):
        try:
            return self.a == C8(other).a
        except (TypeError, ValueError):
            return False

    def __hash__(self):
        return hash(self.a)

    def __repr__(self):
        return "C8(" + ",".join(encode_rational(x) for x in self.a) + ")"

    def to_complex(self) -> complex:
        """Display/benchmark only; never used in certified calculations."""
        z = complex(2 ** -0.5, 2 ** -0.5)
        return sum(float(a) * z**j for j, a in enumerate(self.a))

    def abs_le(self, bound: F) -> bool:
        bound = F(bound)
        if bound < 0:
            return False
        a, b = self.norm_squared()
        return real_sign(a - bound * bound, b) <= 0

    def abs_bounds(self, precision: int = 40) -> tuple[F, F]:
        """Certified dyadic enclosure of the complex modulus."""
        if not self:
            return F(0), F(0)
        a, b = self.norm_squared()
        if b == 0:
            return sqrt_bounds(a, precision)
        work_precision = precision + 8
        while True:
            rlo, rhi = sqrt_bounds(F(2), work_precision)
            lo, hi = (a + b * rlo, a + b * rhi) if b >= 0 else (a + b * rhi, a + b * rlo)
            if lo > 0 and hi - lo <= lo / (1 << precision):
                break
            work_precision *= 2
        return sqrt_bounds(max(F(0), lo), precision)[0], sqrt_bounds(hi, precision)[1]


def real_sign(a: F, b: F) -> int:
    """Sign of a+b sqrt(2), by rational arithmetic."""
    if not b:
        return (a > 0) - (a < 0)
    if not a:
        return (b > 0) - (b < 0)
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    comp = (a * a > 2 * b * b) - (a * a < 2 * b * b)
    return comp if a > 0 else -comp


def sqrt_bounds(x: F, precision: int = 40) -> tuple[F, F]:
    if x < 0:
        raise ValueError("negative radicand")
    rn, rd = isqrt(x.numerator), isqrt(x.denominator)
    if rn * rn == x.numerator and rd * rd == x.denominator:
        exact = F(rn, rd)
        return exact, exact
    # Preserve relative resolution for exponentially small normalization.
    precision += max(0, (x.denominator.bit_length() - x.numerator.bit_length() + 1) // 2)
    scale = 1 << precision
    q = isqrt((x.numerator * scale * scale) // x.denominator)
    lo = F(q, scale)
    return lo, lo if lo * lo == x else F(q + 1, scale)


ONE = C8(1)
ZERO = C8(0)
I = C8((0, 0, 1, 0))
ZETA = C8((0, 1, 0, 0))
LAMBDA = C8((0, F(1, 2), 0, F(-1, 2)))  # 1/sqrt(2)
IPOW = (ONE, I, -ONE, -I)


def row_basis(rows: Iterable[int]) -> tuple[int, ...]:
    pivots = {}
    for value in rows:
        x = value
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    # Canonical reduced basis, ordered by increasing pivot position.
    for p in sorted(pivots):
        for q in pivots:
            if q != p and (pivots[q] >> p) & 1:
                pivots[q] ^= pivots[p]
    return tuple(pivots[p] for p in sorted(pivots))


def rank(rows: Iterable[int]) -> int:
    return len(row_basis(rows))


@dataclass(frozen=True)
class AffineSpace:
    origin: int
    basis: tuple[int, ...]
    free: tuple[int, ...]

    def point(self, y: int) -> int:
        return self.origin ^ xor_sum(self.basis[j] for j in bits(y))


def solve(rows: Iterable[int], rhs: Iterable[int], n: int) -> AffineSpace | None:
    eq = [[int(a), int(b) & 1] for a, b in zip(rows, rhs)]
    if any(a < 0 or a >> n for a, _ in eq):
        raise ValueError("matrix row outside its declared binary domain")
    pivots = []
    at = 0
    for p in range(n):
        pos = next((j for j in range(at, len(eq)) if (eq[j][0] >> p) & 1), None)
        if pos is None:
            continue
        eq[at], eq[pos] = eq[pos], eq[at]
        for j in range(len(eq)):
            if j != at and (eq[j][0] >> p) & 1:
                eq[j][0] ^= eq[at][0]
                eq[j][1] ^= eq[at][1]
        pivots.append(p)
        at += 1
    if any(a == 0 and b for a, b in eq):
        return None
    origin = sum(eq[j][1] << p for j, p in enumerate(pivots))
    free = tuple(j for j in range(n) if j not in pivots)
    basis = tuple((1 << f) | sum(((eq[j][0] >> f) & 1) << p for j, p in enumerate(pivots)) for f in free)
    return AffineSpace(origin, basis, free)


def kernel(rows: Iterable[int], n: int) -> tuple[int, ...]:
    rows = tuple(rows)
    return solve(rows, [0] * len(rows), n).basis


def image_rows(rows: Iterable[int], columns: Iterable[int]) -> tuple[int, ...]:
    columns = tuple(columns)
    return tuple(sum(parity(row & c) << j for j, c in enumerate(columns)) for row in rows)


def inverse(rows: tuple[int, ...]) -> tuple[int, ...]:
    n = len(rows)
    cols = []
    for j in range(n):
        sol = solve(rows, [(i == j) for i in range(n)], n)
        if sol is None or sol.basis:
            raise ValueError("singular matrix")
        cols.append(sol.origin)
    return tuple(sum(((cols[j] >> i) & 1) << j for j in range(n)) for i in range(n))


def matvec(rows: Iterable[int], x: int) -> int:
    return sum(parity(r & x) << j for j, r in enumerate(rows))


def span_coordinates(basis: tuple[int, ...], vector: int, n: int) -> int:
    rows = tuple(sum(((b >> j) & 1) << i for i, b in enumerate(basis)) for j in range(n))
    out = solve(rows, [(vector >> j) & 1 for j in range(n)], len(basis))
    if out is None:
        raise ValueError("vector outside span")
    return out.origin


def affine_hull(points: Iterable[int], n: int) -> AffineSpace | None:
    pts = tuple(points)
    if not pts:
        return None
    return AffineSpace(pts[0], row_basis(p ^ pts[0] for p in pts), ())


@dataclass(frozen=True)
class Phase:
    """F=c+sum linear[j]x_j+2sum upper[j,k]x_jx_k modulo four."""
    n: int
    constant: int
    linear: tuple[int, ...]
    upper: tuple[int, ...]

    def __post_init__(self):
        if len(self.linear) != self.n or len(self.upper) != self.n:
            raise ValueError("phase dimension mismatch")
        if any(r >> self.n or r & ((1 << (j + 1)) - 1) for j, r in enumerate(self.upper)):
            raise ValueError("mixed phase rows must be strictly upper triangular")
        object.__setattr__(self, "constant", self.constant % 4)
        object.__setattr__(self, "linear", tuple(a % 4 for a in self.linear))

    @classmethod
    def zero(cls, n: int):
        return cls(n, 0, (0,) * n, (0,) * n)

    @classmethod
    def from_polar(cls, rows: tuple[int, ...]):
        n = len(rows)
        if any(((rows[i] >> j) ^ (rows[j] >> i)) & 1 for i in range(n) for j in range(n)):
            raise ValueError("polarization must be symmetric")
        return cls(n, 0, tuple((r >> j) & 1 for j, r in enumerate(rows)), tuple(r & ~((1 << (j + 1)) - 1) for j, r in enumerate(rows)))

    def __call__(self, x: int) -> int:
        return (self.constant + sum(self.linear[j] + 2 * parity(self.upper[j] & x) for j in bits(x))) % 4

    def polar(self) -> tuple[int, ...]:
        rows = [self.upper[j] | ((self.linear[j] & 1) << j) for j in range(self.n)]
        for j, r in enumerate(self.upper):
            for k in bits(r):
                rows[k] |= 1 << j
        return tuple(rows)

    def restrict(self, origin: int, columns: Iterable[int]) -> "Phase":
        cols = tuple(columns)
        c = self(origin)
        lin = tuple((self(origin ^ v) - c) % 4 for v in cols)
        upper = []
        for j, v in enumerate(cols):
            row = 0
            for k in range(j + 1, len(cols)):
                delta = (self(origin ^ v ^ cols[k]) - c - lin[j] - lin[k]) % 4
                assert delta in (0, 2)
                row |= (delta // 2) << k
            upper.append(row)
        return Phase(len(cols), c, lin, tuple(upper))

    def add_bit(self, form: int, coefficient: int = 1) -> "Phase":
        """Add coefficient * (XOR of the selected bits), as a Z/4 value."""
        a = coefficient % 4
        lin = tuple((v + a * ((form >> j) & 1)) % 4 for j, v in enumerate(self.linear))
        upper = tuple(r ^ ((form & ~((1 << (j + 1)) - 1)) if ((form >> j) & 1) and a & 1 else 0) for j, r in enumerate(self.upper))
        return Phase(self.n, self.constant, lin, upper)

    def scaled(self, coefficient: int) -> "Phase":
        return Phase(self.n, coefficient * self.constant, tuple(coefficient * a for a in self.linear), self.upper if coefficient & 1 else (0,) * self.n)

    def with_constant(self, c: int) -> "Phase":
        return Phase(self.n, c, self.linear, self.upper)


def gauss_sum(phase: Phase) -> C8:
    """Polynomial quadratic elimination, not enumeration of assignments."""
    factor = ONE
    current = phase
    while current.n:
        j = current.n - 1
        a = current.linear[j]
        ell = current.polar()[j] & ((1 << j) - 1)
        base = Phase(j, current.constant, current.linear[:j], tuple(r & ((1 << j) - 1) for r in current.upper[:j]))
        if a & 1:
            factor *= ONE + IPOW[a]
            current = base.add_bit(ell, -a)
        else:
            sol = solve([ell], [a // 2], j)
            if sol is None:
                return ZERO
            factor *= 2
            current = base.restrict(sol.origin, sol.basis)
    return factor * IPOW[current.constant]


def ceil_fraction(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def ceil_log2_positive(x: F) -> int:
    if x <= 0:
        raise ValueError("positive argument required")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    power = F(1 << e) if e >= 0 else F(1, 1 << -e)
    return e if x <= power else e + 1
