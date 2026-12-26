"""Lossless JSON strings shared by the weighted-sum and Clifford certificates.

Ordinary entries keep the existing Fraction syntax. At most 2048 bits take
617 decimal digits, below Python's smallest configurable guard (640). For
larger entries both integers use hexadecimal, with a versioned prefix. This
never changes the interpreter's string-conversion limits.
"""
from fractions import Fraction


def encode_rational(value: Fraction) -> str:
    x = Fraction(value)
    n, d = x.numerator, x.denominator
    if max(n.bit_length(), d.bit_length()) <= 2048:
        return str(x)
    return f"qhex1:{n:x}/{d:x}"


def decode_rational(encoded: str) -> Fraction:
    if encoded.startswith("qhex1:"):
        n, d = encoded[6:].split("/")
        return Fraction(int(n, 16), int(d, 16))
    return Fraction(encoded)
