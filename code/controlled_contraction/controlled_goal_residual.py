"""Physical-scale paired residual certificates and a conditional tree driver.

Vectors are exact rational Gaussian sums times 2**(-h/2).  The literal
alphabet is H,Z,CZ,CCZ.  A rational center requires an even total exponent;
expectation circuits U^dagger Z U and all their residual children satisfy
that contract.  No universal trajectory policy is supplied.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum
from controlled_rerepresentation import gaussian_overlap


def validated_gates(n, gates):
    sizes = {'H': 1, 'Z': 1, 'CZ': 2, 'CCZ': 3}
    result = []
    for gate in gates:
        gate = tuple(gate)
        if not gate or gate[0] not in sizes or len(gate) != 1 + sizes[gate[0]]:
            raise ValueError('literal H,Z,CZ,CCZ gate required')
        wires = gate[1:]
        if any(not isinstance(i, int) or not 0 <= i < n for i in wires):
            raise ValueError('invalid gate wire')
        if len(set(wires)) != len(wires):
            raise ValueError('gate wires must be distinct')
        result.append(gate)
    return tuple(result)


def raw_overlap(a: GSum, b: GSum):
    if a.n != b.n:
        raise ValueError('boundary mismatch')
    return sum((gaussian_overlap(x, y) for x in a.terms for y in b.terms), F(0))


@dataclass(frozen=True)
class ScaledGaussian:
    numerator: GSum
    exponent: int = 0

    def __post_init__(self):
        if not isinstance(self.numerator, GSum):
            raise TypeError('an explicit Gaussian sum is required')
        if not isinstance(self.exponent, int) or self.exponent < 0:
            raise ValueError('nonnegative integer physical exponent required')

    @property
    def n(self):
        return self.numerator.n

    def norm_squared(self):
        return self.numerator.mass() / (1 << self.exponent)

    def scaled(self, coefficient):
        return ScaledGaussian(self.numerator.scaled(F(coefficient)), self.exponent)

    def updated(self, gate):
        gate = validated_gates(self.n, (gate,))[0]
        return ScaledGaussian(self.numerator.update(gate),
                              self.exponent + int(gate[0] == 'H'))

    def minus(self, other):
        if self.n != other.n or self.exponent != other.exponent:
            raise ValueError('residual vectors require matching natural scales')
        return ScaledGaussian(self.numerator.plus(other.numerator.scaled(-1)),
                              self.exponent)


def basis_state(n, bits=0):
    if not isinstance(n, int) or n < 0 or not isinstance(bits, int) or not 0 <= bits < 1 << n:
        raise ValueError('invalid basis state')
    atom = BoundaryKernel(n, frozenset(),
                          tuple(Affine(1 << i, (bits >> i) & 1) for i in range(n)), F(1))
    return ScaledGaussian(GSum(n, (atom,)))


def expectation_word(n, gates, parity=1):
    gates = validated_gates(n, gates)
    if not isinstance(parity, int) or not 0 <= parity < 1 << n:
        raise ValueError('invalid output parity')
    return gates + tuple(('Z', i) for i in range(n) if parity >> i & 1) + gates[::-1]


def upper_sqrt(value, bits=32):
    """Exact dyadic upper bound, within 2**(-bits), on sqrt(value)."""
    value = F(value)
    if value < 0 or not isinstance(bits, int) or bits < 0:
        raise ValueError('nonnegative square and precision required')
    numerator = value.numerator << (2 * bits)
    denominator = value.denominator
    root = isqrt(numerator // denominator)
    if root * root * denominator < numerator:
        root += 1
    return F(root, 1 << bits)


def physical_pair(a, b, total_exponent=None):
    total = a.exponent + b.exponent
    if total_exponent is not None and total != total_exponent:
        raise ValueError('inconsistent physical pairing scale')
    if total % 2:
        raise ValueError('rational interface requires an even total exponent')
    return raw_overlap(a.numerator, b.numerator) / (1 << (total // 2))


def make_trajectories(initial, final, gates, compress=None):
    """Construct both trajectories; compress(state,direction,cut) is explicit.

    A compressor must retain the natural exponent. Its computational cost
    is external to the algebraic certificate and belongs to the policy.
    """
    if initial.n != final.n:
        raise ValueError('boundary mismatch')
    gates = validated_gates(initial.n, gates)
    compress = compress or (lambda state, direction, cut: state)

    def recode(state, direction, cut):
        out = compress(state, direction, cut)
        if not isinstance(out, ScaledGaussian) or out.n != state.n or out.exponent != state.exponent:
            raise ValueError('compressor changed boundary or natural scale')
        return out

    forward = [initial]
    for i, gate in enumerate(gates, 1):
        forward.append(recode(forward[-1].updated(gate), 'forward', i))
    backward = [None] * (len(gates) + 1)
    backward[-1] = final
    for i in range(len(gates) - 1, -1, -1):
        backward[i] = recode(backward[i + 1].updated(gates[i]), 'backward', i)
    return tuple(forward), tuple(backward)


@dataclass(frozen=True)
class ResidualChild:
    forward_step: int
    backward_step: int
    weight: F
    initial: ScaledGaussian
    final: ScaledGaussian
    gates: tuple


@dataclass(frozen=True)
class ResidualCertificate:
    gates: tuple
    forward: tuple
    backward: tuple
    forward_defects: tuple
    backward_defects: tuple
    forward_squares: tuple
    backward_squares: tuple
    forward_bounds: tuple
    backward_bounds: tuple
    center: F
    radius: F
    total_exponent: int
    norm_bits: int

    @property
    def interval(self):
        return self.center - self.radius, self.center + self.radius

    def children(self):
        for i, (r, alpha) in enumerate(zip(self.forward_defects, self.forward_bounds)):
            if not alpha:
                continue
            for j in range(i + 1, len(self.gates)):
                beta = self.backward_bounds[j]
                if not beta:
                    continue
                yield ResidualChild(i + 1, j + 1, alpha * beta,
                                    r.scaled(1 / alpha),
                                    self.backward_defects[j].scaled(1 / beta),
                                    self.gates[i + 1:j])


def certify_trajectories(gates, forward, backward, *, norm_bits=32):
    forward, backward = tuple(forward), tuple(backward)
    if not forward or not backward:
        raise ValueError('boundary trajectories required')
    n = forward[0].n
    gates = validated_gates(n, gates)
    length = len(gates)
    if len(forward) != length + 1 or len(backward) != length + 1:
        raise ValueError('one trajectory vector per chronological cut required')
    if any(not isinstance(v, ScaledGaussian) or v.n != n for v in forward + backward):
        raise ValueError('invalid trajectory vector')
    if forward[0].norm_squared() > 1 or backward[-1].norm_squared() > 1:
        raise ValueError('recursive boundary norms must be at most one')
    total = forward[0].exponent + backward[-1].exponent + sum(g[0] == 'H' for g in gates)
    if total % 2:
        raise ValueError('rational center requires even total exponent')
    r, s = [], []
    for i, gate in enumerate(gates):
        r.append(forward[i + 1].minus(forward[i].updated(gate)))
        s.append(backward[i].minus(backward[i + 1].updated(gate)))
    for i in range(length + 1):
        if forward[i].exponent + backward[i].exponent != total:
            raise ValueError('trajectories do not use the natural physical scales')
    ra = tuple(v.norm_squared() for v in r)
    sb = tuple(v.norm_squared() for v in s)
    alpha = tuple(upper_sqrt(v, norm_bits) for v in ra)
    beta = tuple(upper_sqrt(v, norm_bits) for v in sb)
    center = physical_pair(backward[-1], forward[-1], total)
    center -= sum((physical_pair(backward[i + 1], r[i], total)
                   for i in range(length)), F(0))
    suffix = F(0)
    radius = F(0)
    for i in range(length - 1, -1, -1):
        radius += alpha[i] * suffix
        suffix += beta[i]
    return ResidualCertificate(gates, forward, backward, tuple(r), tuple(s),
                               ra, sb, alpha, beta, center, radius, total, norm_bits)


def verify_certificate(certificate):
    """Recompute from represented trajectories; reject altered derived fields."""
    try:
        rebuilt = certify_trajectories(certificate.gates, certificate.forward,
                                       certificate.backward, norm_bits=certificate.norm_bits)
        return rebuilt == certificate
    except (TypeError, ValueError, ArithmeticError, AttributeError):
        return False


class ResidualCapExceeded(ValueError):
    def __init__(self, certificate, cap):
        self.certificate = certificate
        self.cap = cap
        super().__init__(f'residual mass {certificate.radius} exceeds cap {cap}; target unresolved')


class ResidualWorkExceeded(ValueError):
    pass


@dataclass(frozen=True)
class TreeResult:
    center: F
    radius: F
    nodes: int
    unresolved_leaves: int
    depth_reached: int
    maximum_reduction_mass: F


def expand_residual_tree(initial, final, gates, policy, *, depth, mass_cap=F(1, 2),
                         norm_bits=32, max_nodes=10000):
    """Verify and expand a supplied hereditary policy to a bounded depth.

    policy(initial,final,gates) returns (forward,backward) trajectories.
    A failed mass cap raises with its certificate, never drops the target.
    Terminal intervals of length zero or one are contracted exactly.
    max_nodes bounds the tree, not the cost of an arbitrary supplied policy
    or Gaussian expansion; per-node construction work is a separate contract.
    """
    if not isinstance(depth, int) or depth < 0 or not isinstance(max_nodes, int) or max_nodes < 1:
        raise ValueError('nonnegative depth and positive work cap required')
    mass_cap = F(mass_cap)
    if not 0 < mass_cap < 1:
        raise ValueError('a strict positive contraction cap is required')
    if initial.n != final.n or initial.norm_squared() > 1 or final.norm_squared() > 1:
        raise ValueError('compatible subnormalized boundary vectors required')
    gates = validated_gates(initial.n, gates)
    total = initial.exponent + final.exponent + sum(g[0] == 'H' for g in gates)
    if total % 2:
        raise ValueError('rational target requires even total exponent')
    nodes = leaves = deepest = 0
    largest_mass = F(0)

    def visit(a, b, word, remaining, level):
        nonlocal nodes, leaves, deepest, largest_mass
        nodes += 1
        if nodes > max_nodes:
            raise ResidualWorkExceeded('explicit tree node cap exhausted; target unresolved')
        deepest = max(deepest, level)
        if len(word) <= 1:
            state = a if not word else a.updated(word[0])
            return physical_pair(b, state), F(0)
        if remaining == 0:
            leaves += 1
            return F(0), F(1)
        fwd, back = policy(a, b, word)
        if not fwd or not back or fwd[0] != a or back[-1] != b:
            raise ValueError('policy changed the exact target boundaries')
        cert = certify_trajectories(word, fwd, back, norm_bits=norm_bits)
        if cert.radius > mass_cap:
            raise ResidualCapExceeded(cert, mass_cap)
        largest_mass = max(largest_mass, cert.radius)
        center, radius = cert.center, F(0)
        for child in cert.children():
            v, error = visit(child.initial, child.final, child.gates, remaining - 1, level + 1)
            center += child.weight * v
            radius += child.weight * error
        return center, radius

    center, radius = visit(initial, final, gates, depth, 0)
    return TreeResult(center, radius, nodes, leaves, deepest, largest_mass)
