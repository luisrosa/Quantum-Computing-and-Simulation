"""Outward dyadic intervals.  Every certificate uses integer/rational arithmetic.

The implementation has no floating-point or external numerical dependency.
Angles are rational multiples of pi; pi itself is enclosed by Machin's formula
and alternating rational series.  Floating point is used only by test oracles.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

from weighted_quadratic.certificate_rationals import encode_rational
from .metadata import encode_metadata


def _floor(x: F) -> int:
    return x.numerator // x.denominator


def _ceil(x: F) -> int:
    return -((-x.numerator) // x.denominator)


@dataclass(frozen=True)
class RI:
    lo: F
    hi: F
    bits: int = 80

    def __post_init__(self):
        # Never let integer division produce an uncharged float midpoint.
        if isinstance(self.lo, float) or isinstance(self.hi, float):
            raise TypeError("use rational endpoints or explicit rational bounds")
        object.__setattr__(self, "lo", F(self.lo))
        object.__setattr__(self, "hi", F(self.hi))
        if self.bits < 8 or self.lo > self.hi:
            raise ValueError("invalid interval or precision")

    @classmethod
    def enclose(cls, lo, hi=None, bits=80):
        if isinstance(lo, float) or isinstance(hi, float):
            raise TypeError("use rational endpoints or explicit rational bounds")
        lo, hi = F(lo), F(lo if hi is None else hi)
        if lo > hi:
            raise ValueError("reversed interval")
        scale = 1 << bits
        return cls(F(_floor(lo * scale), scale), F(_ceil(hi * scale), scale), bits)

    def _coerce(self, other):
        return other if isinstance(other, RI) else RI.enclose(other, bits=self.bits)

    def __add__(self, other):
        other = self._coerce(other)
        return RI.enclose(self.lo + other.lo, self.hi + other.hi,
                          min(self.bits, other.bits))

    __radd__ = __add__

    def __neg__(self):
        return RI(-self.hi, -self.lo, self.bits)

    def __sub__(self, other):
        return self + (-self._coerce(other))

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __mul__(self, other):
        other = self._coerce(other)
        products = [a * b for a in (self.lo, self.hi)
                    for b in (other.lo, other.hi)]
        return RI.enclose(min(products), max(products),
                          min(self.bits, other.bits))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self._coerce(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval contains zero")
        inverse = RI.enclose(1 / other.hi, 1 / other.lo, other.bits)
        return self * inverse

    def __pow__(self, exponent: int):
        if exponent < 0:
            return RI.enclose(1, bits=self.bits) / (self ** (-exponent))
        result, base = RI.enclose(1, bits=self.bits), self
        while exponent:
            if exponent & 1:
                result = result * base
            base = base * base
            exponent >>= 1
        return result

    @property
    def midpoint(self):
        return (self.lo + self.hi) / 2

    @property
    def radius(self):
        return (self.hi - self.lo) / 2

    @property
    def abs_upper(self):
        return max(abs(self.lo), abs(self.hi))

    def contains(self, value):
        return self.lo <= value <= self.hi

    def intersect(self, lo, hi):
        a, b = max(self.lo, F(lo)), min(self.hi, F(hi))
        if a > b:
            raise ArithmeticError("inconsistent certified interval")
        return RI(a, b, self.bits)

    def as_dict(self):
        return {"lo": encode_rational(self.lo), "hi": encode_rational(self.hi),
                "bits": encode_metadata(self.bits)}


@dataclass(frozen=True)
class CI:
    real: RI
    imag: RI

    @classmethod
    def enclose(cls, real=0, imag=0, bits=80):
        return cls(RI.enclose(real, bits=bits), RI.enclose(imag, bits=bits))

    @property
    def bits(self):
        return min(self.real.bits, self.imag.bits)

    def _coerce(self, other):
        if isinstance(other, CI):
            return other
        if isinstance(other, RI):
            return CI(other, RI.enclose(0, bits=other.bits))
        if isinstance(other, QC):
            return CI.enclose(other.real, other.imag, self.bits)
        return CI.enclose(other, bits=self.bits)

    def __add__(self, other):
        other = self._coerce(other)
        return CI(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return CI(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-self._coerce(other))

    def __mul__(self, other):
        other = self._coerce(other)
        return CI(self.real * other.real - self.imag * other.imag,
                  self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def conjugate(self):
        return CI(self.real, -self.imag)

    @property
    def midpoint(self):
        return QC(self.real.midpoint, self.imag.midpoint)

    @property
    def abs_upper(self):
        # The l1 bound avoids an uncertified square root.
        return self.real.abs_upper + self.imag.abs_upper


@dataclass(frozen=True)
class QC:
    """An exact Gaussian rational, used by reconstruction linear algebra."""
    real: F = F(0)
    imag: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "real", F(self.real))
        object.__setattr__(self, "imag", F(self.imag))

    @staticmethod
    def coerce(other):
        return other if isinstance(other, QC) else QC(F(other))

    def __add__(self, other):
        other = self.coerce(other)
        return QC(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return QC(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __mul__(self, other):
        other = self.coerce(other)
        return QC(self.real * other.real - self.imag * other.imag,
                  self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        d = other.real**2 + other.imag**2
        if not d:
            raise ZeroDivisionError
        p = self * other.conjugate()
        return QC(p.real / d, p.imag / d)

    def conjugate(self):
        return QC(self.real, -self.imag)

    def __bool__(self):
        return bool(self.real or self.imag)


def i_power(k: int) -> QC:
    return (QC(1), QC(0, 1), QC(-1), QC(0, -1))[k % 4]


def _atan_bounds(inverse: int, bits: int):
    x = F(1, inverse)
    total, k = F(0), 0
    threshold = F(1, 1 << bits)
    while True:
        term = x ** (2 * k + 1) / (2 * k + 1)
        total += term if k % 2 == 0 else -term
        nxt = x ** (2 * k + 3) / (2 * k + 3)
        if nxt <= threshold:
            other = total + (nxt if k % 2 else -nxt)
            return min(total, other), max(total, other)
        k += 1


@lru_cache(maxsize=32)
def pi_interval(bits=80):
    a, b = _atan_bounds(5, bits + 8)
    c, d = _atan_bounds(239, bits + 8)
    return RI.enclose(16 * a - 4 * d, 16 * b - 4 * c, bits)


@lru_cache(maxsize=4096)
def sincos_pi(ratio: F, bits=80):
    """Certified sin(pi*ratio), cos(pi*ratio), with exact range reduction."""
    ratio = F(ratio) % 2
    # Reduce to [-pi/4, pi/4]. Otherwise rounded high-order coefficients
    # can be amplified by powers of pi during Horner evaluation.
    quadrant = _floor(2 * ratio + F(1, 2))
    ratio -= F(quadrant, 2)
    if not ratio:
        z = i_power(quadrant)
        return RI.enclose(z.imag, bits=bits), RI.enclose(z.real, bits=bits)
    x = pi_interval(bits) * ratio
    # Taylor's theorem: every real derivative of sin/cos is bounded by one.
    bound, degree = F(1), 0
    goal = F(1, 1 << (bits + 6))
    while bound ** (degree + 1) / factorial(degree + 1) > goal:
        degree += 1
    def series(kind):
        value = RI.enclose(0, bits=bits)
        for k in range(degree, -1, -1):
            if kind == "sin":
                a = F((-1) ** ((k - 1) // 2), factorial(k)) if k & 1 else F(0)
            else:
                a = F((-1) ** (k // 2), factorial(k)) if not k & 1 else F(0)
            value = value * x + a
        remainder = bound ** (degree + 1) / factorial(degree + 1)
        return (value + RI.enclose(-remainder, remainder, bits)).intersect(-1, 1)
    s, c = series("sin"), series("cos")
    return ((s, c), (c, -s), (-s, -c), (-c, s))[quadrant % 4]


def exp_i_pi(ratio, bits=80):
    sine, cosine = sincos_pi(F(ratio), bits)
    return CI(cosine, sine)


@lru_cache(maxsize=32)
def sqrt2_interval(bits=80):
    scale = 1 << bits
    a = isqrt(2 * scale * scale)
    return RI(F(a, scale), F(a + 1, scale), bits)


def solve_gaussian(matrix, rhs):
    """Exact Gaussian-rational elimination; raises on singular input."""
    n = len(rhs)
    a = [[QC.coerce(z) for z in row] + [QC.coerce(y)]
         for row, y in zip(matrix, rhs)]
    if len(a) != n or any(len(row) != n + 1 for row in a):
        raise ValueError("square system required")
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            raise ArithmeticError("singular rational reconstruction matrix")
        a[j], a[pivot] = a[pivot], a[j]
        c = a[j][j]
        a[j] = [z / c for z in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [u - c * v for u, v in zip(a[i], a[j])]
    return [row[-1] for row in a]
