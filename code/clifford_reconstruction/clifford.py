"""Phase-tracked Clifford words and polynomial-time exact basis amplitudes.

Qubit 0 is the low bit.  A word lists gates in chronological order and denotes
G_last ... G_first.  ``a @ b`` denotes the operator product a*b.  Global phases
are eighth roots of unity and are never discarded.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from .arithmetic import CI, RI, sqrt2_interval


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@dataclass(frozen=True)
class Pauli:
    n: int
    x: int = 0
    z: int = 0
    sign: int = 0

    def __post_init__(self):
        if self.n < 0 or not 0 <= self.x < (1 << self.n) or not 0 <= self.z < (1 << self.n):
            raise ValueError("invalid Pauli label")
        object.__setattr__(self, "sign", self.sign % 2)

    def canonical(self):
        return Pauli(self.n, self.x, self.z), (-1 if self.sign else 1)

    def commutes(self, other):
        if self.n != other.n:
            raise ValueError("qubit counts differ")
        return (((self.x & other.z).bit_count() +
                 (self.z & other.x).bit_count()) & 1) == 0

    def word(self):
        gates = tuple(("Z", j) for j in bits(self.z)) + tuple(("X", j) for j in bits(self.x))
        return Word(self.n, gates, 4 * self.sign + 2 * (self.x & self.z).bit_count())


@dataclass(frozen=True)
class Word:
    n: int
    gates: tuple = ()
    phase8: int = 0

    def __post_init__(self):
        object.__setattr__(self, "gates", tuple(tuple(g) for g in self.gates))
        object.__setattr__(self, "phase8", self.phase8 % 8)
        arities = {"H": 1, "S": 1, "SDG": 1, "X": 1, "Z": 1,
                   "CX": 2, "CZ": 2, "SWAP": 2}
        for gate in self.gates:
            if gate[0] not in arities or len(gate) != arities[gate[0]] + 1:
                raise ValueError("unsupported Clifford gate")
            if any(not isinstance(j, int) or not 0 <= j < self.n for j in gate[1:]):
                raise ValueError("invalid gate qubit")
            if len(gate) == 3 and gate[1] == gate[2]:
                raise ValueError("two-qubit gate needs distinct qubits")

    def __matmul__(self, other):
        if self.n != other.n:
            raise ValueError("qubit counts differ")
        return Word(self.n, other.gates + self.gates, self.phase8 + other.phase8)

    def dagger(self):
        inv = {"S": "SDG", "SDG": "S"}
        return Word(self.n, tuple((inv.get(g[0], g[0]),) + g[1:]
                                  for g in reversed(self.gates)), -self.phase8)

    def conjugate(self, pauli):
        """Return O P O^dagger, including the Hermitian Pauli sign."""
        if self.n != pauli.n:
            raise ValueError("qubit counts differ")
        x, z, s = pauli.x, pauli.z, pauli.sign
        def apply(g):
            nonlocal x, z, s
            name, a = g[:2]
            xa, za = (x >> a) & 1, (z >> a) & 1
            if name == "H":
                s ^= xa & za
                if xa != za:
                    x ^= 1 << a
                    z ^= 1 << a
            elif name in ("S", "SDG"):
                s ^= xa & za
                if name == "SDG":
                    s ^= xa
                z ^= xa << a
            elif name == "X":
                s ^= za
            elif name == "Z":
                s ^= xa
            elif name == "CX":
                b = g[2]
                xb, zb = (x >> b) & 1, (z >> b) & 1
                s ^= xa & zb & (xb ^ za ^ 1)
                x ^= xa << b
                z ^= zb << a
            elif name == "CZ":
                apply(("H", g[2])); apply(("CX", a, g[2])); apply(("H", g[2]))
            elif name == "SWAP":
                b = g[2]
                if xa != ((x >> b) & 1):
                    x ^= (1 << a) | (1 << b)
                if za != ((z >> b) & 1):
                    z ^= (1 << a) | (1 << b)
        for gate in self.gates:
            apply(gate)
        return Pauli(self.n, x, z, s)

    def amplitude(self, output: int, initial: int = 0):
        """Exact <output|O|initial>, with polynomial work in word length."""
        if not 0 <= initial < (1 << self.n) or not 0 <= output < (1 << self.n):
            raise ValueError("invalid basis address")
        wires = [(0, (initial >> j) & 1) for j in range(self.n)]
        phase, h = Quadratic(), 0
        for gate in self.gates:
            name, j = gate[:2]
            if name == "H":
                y = (1 << h, 0)
                phase.add_variable(h)
                phase.add_product(wires[j], y)
                wires[j] = y
                h += 1
            elif name in ("S", "SDG", "Z"):
                phase.add_affine({"S": 1, "SDG": 3, "Z": 2}[name], wires[j])
            elif name == "X":
                a, b = wires[j]
                wires[j] = (a, b ^ 1)
            elif name == "CX":
                k = gate[2]
                wires[k] = (wires[k][0] ^ wires[j][0], wires[k][1] ^ wires[j][1])
            elif name == "CZ":
                phase.add_product(wires[j], wires[gate[2]])
            elif name == "SWAP":
                k = gate[2]
                wires[j], wires[k] = wires[k], wires[j]
        constraints = [(a, b ^ ((output >> j) & 1))
                       for j, (a, b) in enumerate(wires)]
        affine = solve_affine(h, constraints)
        if affine is None:
            return ExactAmplitude.zero()
        substituted = phase.substitute(affine)
        result = substituted.sum_exact()
        if result.is_zero:
            return result
        return ExactAmplitude(result.sqrt2_power - h, result.phase8 + self.phase8)


def pauli_rotation_clifford(pauli, quarter_turns: int):
    """Exact exp(-i*pi*quarter_turns*P/4), global phase included."""
    p, sign = pauli.canonical()
    k = int(quarter_turns) * sign
    support = list(bits(p.x | p.z))
    if not support:
        return Word(p.n, (), -k)
    gates = []
    for j in support:
        if (p.x >> j) & 1:
            if (p.z >> j) & 1:
                gates.append(("SDG", j))
            gates.append(("H", j))
    pivot = support[0]
    gates.extend(("CX", j, pivot) for j in support[1:])
    u = Word(p.n, tuple(gates))
    rz = Word(p.n, tuple(("S", pivot) for _ in range(k % 4)), -k)
    return u.dagger() @ rz @ u


@dataclass(frozen=True)
class ExactAmplitude:
    sqrt2_power: int = 0
    phase8: int = 0
    is_zero: bool = False

    def __post_init__(self):
        object.__setattr__(self, "phase8", self.phase8 % 8)

    @classmethod
    def zero(cls):
        return cls(0, 0, True)

    def interval(self, precision=80):
        if self.is_zero:
            return CI.enclose(0, bits=precision)
        exponent, parity = divmod(self.sqrt2_power, 2)
        factor = RI.enclose(F(2) ** exponent, bits=precision)
        if parity:
            factor = factor * sqrt2_interval(precision)
        v = sqrt2_interval(precision) / 2
        z = RI.enclose(0, bits=precision)
        one = RI.enclose(1, bits=precision)
        roots = (CI(one, z), CI(v, v), CI(z, one), CI(-v, v),
                 CI(-one, z), CI(-v, -v), CI(z, -one), CI(v, -v))
        return roots[self.phase8] * factor


class Quadratic:
    """c + sum a_j x_j + 2 sum b_jk x_j x_k modulo four."""
    def __init__(self):
        self.c, self.a, self.b = 0, {}, set()

    def add_variable(self, j):
        self.a.setdefault(j, 0)

    def linear(self, j, value):
        self.a[j] = (self.a.get(j, 0) + value) % 4

    def edge(self, j, k):
        if j == k:
            self.linear(j, 2)
        else:
            pair = tuple(sorted((j, k)))
            if pair in self.b:
                self.b.remove(pair)
            else:
                self.b.add(pair)

    def add_affine(self, coefficient, affine):
        mask, constant = affine
        coefficient %= 4
        self.c = (self.c + coefficient * constant) % 4
        signed = coefficient if constant == 0 else -coefficient
        variables = list(bits(mask))
        for j in variables:
            self.linear(j, signed)
        if coefficient & 1:
            for i, j in enumerate(variables):
                for k in variables[i + 1:]:
                    self.edge(j, k)

    def add_product(self, left, right):
        """Add 2 * left * right, where left/right are binary affine bits."""
        lm, lc = left
        rm, rc = right
        self.c = (self.c + 2 * lc * rc) % 4
        if lc:
            for j in bits(rm):
                self.linear(j, 2)
        if rc:
            for j in bits(lm):
                self.linear(j, 2)
        for j in bits(lm):
            for k in bits(rm):
                self.edge(j, k)

    def substitute(self, affine):
        result = Quadratic()
        result.c = self.c
        count = max((a.bit_length() for a, _ in affine), default=0)
        for j in range(count):
            result.add_variable(j)
        for j, coefficient in self.a.items():
            result.add_affine(coefficient, affine[j])
        for j, k in self.b:
            result.add_product(affine[j], affine[k])
        return result

    def _remove(self, vertices):
        for j in vertices:
            del self.a[j]
        self.b = {e for e in self.b if not any(j in vertices for j in e)}

    def sum_exact(self):
        """Eliminate odd linear terms, then hyperbolic binary pairs."""
        power, root = 0, 0
        while self.a:
            odd = next((j for j, a in self.a.items() if a & 1), None)
            if odd is not None:
                a = self.a[odd]
                mask = sum(1 << (k if j == odd else j)
                           for j, k in self.b if odd in (j, k))
                self._remove({odd})
                self.add_affine(-a, (mask, 0))
                power += 1
                root += 1 if a == 1 else -1
            elif self.b:
                j, k = min(self.b)
                left = sum(1 << (v if u == j else u)
                           for u, v in self.b if j in (u, v) and k not in (u, v))
                right = sum(1 << (v if u == k else u)
                            for u, v in self.b if k in (u, v) and j not in (u, v))
                aj, ak = self.a[j] // 2, self.a[k] // 2
                self._remove({j, k})
                self.add_product((left, aj), (right, ak))
                power += 2
            else:
                if any(a == 2 for a in self.a.values()):
                    return ExactAmplitude.zero()
                power += 2 * len(self.a)
                self.a.clear()
        return ExactAmplitude(power, root + 2 * self.c)


def solve_affine(n, constraints):
    """Binary equations mask.dot(x)=rhs -> affine free-coordinate map."""
    rows = []
    pivots = []
    for mask, rhs in constraints:
        for p, (a, b) in zip(pivots, rows):
            if (mask >> p) & 1:
                mask ^= a
                rhs ^= b
        if not mask:
            if rhs:
                return None
            continue
        p = (mask & -mask).bit_length() - 1
        for i, (a, b) in enumerate(rows):
            if (a >> p) & 1:
                rows[i] = (a ^ mask, b ^ rhs)
        position = sum(q < p for q in pivots)
        pivots.insert(position, p)
        rows.insert(position, (mask, rhs))
    free = [j for j in range(n) if j not in set(pivots)]
    indices = {j: i for i, j in enumerate(free)}
    result = [(0, 0)] * n
    for j in free:
        result[j] = (1 << indices[j], 0)
    for p, (mask, rhs) in zip(pivots, rows):
        result[p] = (sum(1 << indices[j] for j in free if (mask >> j) & 1), rhs)
    return result
