"""Relative Clifford folds, effective bandwidth, and capped certified jets."""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as F
from math import comb, factorial

from weighted_quadratic.certificate_rationals import encode_rational
from .arithmetic import CI, RI, i_power, sincos_pi
from .clifford import Pauli, Word, pauli_rotation_clifford
from .metadata import encode_metadata


@dataclass(frozen=True)
class Rotation:
    pauli: Pauli
    alpha_pi: F
    frequency: int = 0

    def __post_init__(self):
        if not isinstance(self.frequency, int):
            raise ValueError("frequency must be an integer")
        p, sign = self.pauli.canonical()
        object.__setattr__(self, "pauli", p)
        object.__setattr__(self, "alpha_pi", F(self.alpha_pi) * sign)
        object.__setattr__(self, "frequency", self.frequency * sign)


@dataclass(frozen=True)
class Circuit:
    n: int
    blocks: tuple
    observable: Pauli
    basis: int = 0
    preparation: Word | None = None
    final: Word | None = None

    def __post_init__(self):
        object.__setattr__(self, "blocks", tuple(tuple(b) for b in self.blocks))
        if self.observable.n != self.n or not 0 <= self.basis < (1 << self.n):
            raise ValueError("invalid observable or basis address")
        for block in self.blocks:
            if any(g.pauli.n != self.n for g in block):
                raise ValueError("qubit counts differ")
            if any(not a.pauli.commutes(b.pauli)
                   for i, a in enumerate(block) for b in block[i + 1:]):
                raise ValueError("each supplied block must commute")
        for name in ("preparation", "final"):
            value = getattr(self, name)
            if value is None:
                object.__setattr__(self, name, Word(self.n))
            elif value.n != self.n:
                raise ValueError("qubit counts differ")

    @property
    def rotations(self):
        return sum(map(len, self.blocks))

    @property
    def raw_degree(self):
        return 2 * sum(abs(g.frequency) for block in self.blocks for g in block)

    def initial_observable(self):
        return self.final.dagger() @ self.observable.word() @ self.final


def greedy_blocks(rotations):
    result, current = [], []
    for g in rotations:
        if any(not g.pauli.commutes(h.pauli) for h in current):
            result.append(tuple(current))
            current = []
        current.append(g)
    if current:
        result.append(tuple(current))
    return tuple(result)


def relative_fold(block, observable):
    """Residual rotations, or None if the sufficient commutation test fails."""
    transported = [observable.conjugate(g.pauli) for g in block]
    axes = [g.pauli for g in block] + transported
    if any(not p.commutes(q) for i, p in enumerate(axes) for q in axes[i + 1:]):
        return None
    angles = {}
    for g, transported_p in zip(block, transported):
        p, sign = transported_p.canonical()
        for q, a, f in ((p, sign * g.alpha_pi, sign * g.frequency),
                        (g.pauli, -g.alpha_pi, -g.frequency)):
            key = (q.x, q.z)
            old_a, old_f = angles.get(key, (F(0), 0))
            angles[key] = (old_a + a, old_f + f)
    return tuple(Rotation(Pauli(observable.n, x, z), a, f)
                 for (x, z), (a, f) in sorted(angles.items()) if a or f)


@dataclass(frozen=True)
class BandwidthCertificate:
    degree: int
    raw_degree: int
    constant_folded_blocks: int
    final_relative_bound: bool


def certify_bandwidth(circuit):
    """Syntax-only global bound; never infers degree from sampled values."""
    observable = circuit.initial_observable()
    removed = 0
    for j in range(len(circuit.blocks) - 1, -1, -1):
        residual = relative_fold(circuit.blocks[j], observable)
        if residual is None:
            d = 2 * sum(abs(g.frequency) for b in circuit.blocks[:j + 1] for g in b)
            return BandwidthCertificate(d, circuit.raw_degree, removed, False)
        if all(g.frequency == 0 and (4 * g.alpha_pi).denominator == 1 for g in residual):
            for g in residual:
                observable = pauli_rotation_clifford(g.pauli, int(4 * g.alpha_pi)) @ observable
            removed += 1
        else:
            d = sum(abs(g.frequency) for g in residual)
            d += 2 * sum(abs(g.frequency) for b in circuit.blocks[:j] for g in b)
            return BandwidthCertificate(d, circuit.raw_degree, removed, True)
    return BandwidthCertificate(0, circuit.raw_degree, removed, False)


@dataclass
class JetResult:
    status: str
    anchor_pi: F
    order: int
    normalization_degree: int
    intervals: tuple = ()
    reason: str = ""
    precision_bits: int = 0
    stats: dict = field(default_factory=dict)

    @property
    def ok(self):
        return self.status == "ok"

    def as_dict(self):
        return encode_metadata({
                "status": self.status, "anchor_pi": encode_rational(self.anchor_pi),
                "order": self.order, "normalization_degree": self.normalization_degree,
                "intervals": [x.as_dict() for x in self.intervals],
                "reason": self.reason, "precision_bits": self.precision_bits,
                "stats": self.stats})


@dataclass(frozen=True)
class _Term:
    order: int
    defects: int
    coefficient: CI
    word: Word


class _BudgetExceeded(Exception):
    pass


def _factor_terms(rotation, anchor, max_order, bits):
    angle = rotation.alpha_pi + rotation.frequency * anchor
    clifford = (4 * angle).denominator == 1
    if clifford:
        constant = [(CI.enclose(1, bits=bits),
                     pauli_rotation_clifford(rotation.pauli, int(4 * angle)))]
    else:
        sine, cosine = sincos_pi(angle, bits)
        constant = [(CI(cosine, RI.enclose(0, bits=bits)), Word(rotation.pauli.n)),
                    (CI(RI.enclose(0, bits=bits), -sine), rotation.pauli.word())]
    for q in range(max_order + 1):
        if q and rotation.frequency == 0:
            break
        scalar = i_power(-q) * F(rotation.frequency**q, factorial(q))
        power = rotation.pauli.word() if q & 1 else Word(rotation.pauli.n)
        for c, w in constant:
            yield q, int(not clifford), c * scalar, w @ power


def _evaluate_once(circuit, anchor, order, cap, degree, bits, max_terms):
    stats = {"created_terms": 1, "max_live_terms": 1, "max_defects": 0,
             "fold_tests": 0, "successful_folds": 0, "fallback_rotations": 0,
             "amplitude_evaluations": 0}
    terms = [_Term(0, 0, CI.enclose(1, bits=bits), circuit.initial_observable())]

    def expand(inputs, rotation, side, waiting):
        outputs = []
        for i, term in enumerate(inputs):
            angle = rotation.alpha_pi + rotation.frequency * anchor
            new_defects = term.defects + int((4 * angle).denominator != 1)
            if new_defects > cap:
                stats["max_defects"] = max(stats["max_defects"], new_defects)
                raise _BudgetExceeded("per-branch relative defect cap exceeded")
            for q, defect, scalar, word in _factor_terms(rotation, anchor, order - term.order, bits):
                if max_terms is not None and stats["created_terms"] >= max_terms:
                    raise _BudgetExceeded("explicit term-work cap exceeded")
                w = word @ term.word if side == "left" else term.word @ word
                outputs.append(_Term(term.order + q, term.defects + defect,
                                     term.coefficient * scalar, w))
                stats["created_terms"] += 1
                stats["max_defects"] = max(stats["max_defects"], term.defects + defect)
                # Count the logical frontier, including pending siblings and
                # partial output even if the next branch exhausts the budget.
                live = waiting + len(inputs) - i - 1 + len(outputs)
                stats["max_live_terms"] = max(stats["max_live_terms"], live)
        return outputs

    try:
        for block in reversed(circuit.blocks):
            all_terms = []
            for index, term in enumerate(terms):
                waiting = len(terms) - index - 1 + len(all_terms)
                stats["fold_tests"] += 1
                residual = relative_fold(block, term.word)
                current = [term]
                if residual is not None:
                    stats["successful_folds"] += 1
                    for rotation in residual:
                        current = expand(current, rotation, "left", waiting)
                else:
                    for rotation in reversed(block):
                        stats["fallback_rotations"] += 1
                        inverse = Rotation(rotation.pauli, -rotation.alpha_pi, -rotation.frequency)
                        current = expand(current, inverse, "left", waiting)
                        current = expand(current, rotation, "right", waiting)
                all_terms.extend(current)
            terms = all_terms
            stats["max_live_terms"] = max(stats["max_live_terms"], len(terms))
    except _BudgetExceeded as exc:
        return JetResult("erasure", anchor, order, degree, reason=str(exc),
                         precision_bits=bits, stats=stats)

    coefficients = [CI.enclose(0, bits=bits) for _ in range(order + 1)]
    for term in terms:
        observable = circuit.preparation.dagger() @ term.word @ circuit.preparation
        amplitude = observable.amplitude(circuit.basis, circuit.basis).interval(bits)
        stats["amplitude_evaluations"] += 1
        coefficients[term.order] = coefficients[term.order] + term.coefficient * amplitude
    intervals = []
    for q, c in enumerate(coefficients):
        c = c * F(factorial(q), degree**q)
        if not c.imag.contains(0):
            raise ArithmeticError("Hermitian expectation acquired nonreal certified coefficient")
        intervals.append(c.real)
    return JetResult("ok", anchor, order, degree, tuple(intervals),
                     precision_bits=bits, stats=stats)


def evaluate_jet(circuit, anchor_pi=F(0), order=0, cap=0, degree=1,
                 eta=F(1, 1 << 30), max_bits=4096, max_terms=None):
    """Return enclosures of E^(q)(pi*anchor_pi)/degree^q or a sound erasure.

    The derivative is with respect to theta in radians, not anchor_pi.
    ``degree`` is a positive normalization scale here.  The high-level grid
    routine computes the global Fourier degree by certify_bandwidth.
    """
    anchor, eta = F(anchor_pi), F(eta)
    if order < 0 or cap < 0 or degree <= 0 or eta <= 0:
        raise ValueError("invalid order, cap, normalization degree, or tolerance")
    if max_terms is not None and (not isinstance(max_terms, int) or max_terms < 0):
        raise ValueError("term-work cap must be a nonnegative integer")
    frequency = max((abs(g.frequency) for b in circuit.blocks for g in b), default=0)
    m = circuit.rotations
    target_bits = max(0, eta.denominator.bit_length() - eta.numerator.bit_length() + 2)
    bits = max(32, target_bits + cap + comb(2 * m + order, order).bit_length()
               + order * (2 * m * frequency + 2).bit_length() + 24)
    if bits > max_bits:
        return JetResult("erasure", anchor, order, degree,
                         reason="requested precision exceeds explicit precision cap",
                         stats={"precision_attempts": 0, "max_live_terms": 0,
                                "total_created_terms": 0, "total_amplitude_evaluations": 0})
    attempts, total_terms, total_amplitudes, peak = 0, 0, 0, 0
    while True:
        remaining = None if max_terms is None else max_terms - total_terms
        if remaining is not None and remaining < 1:
            return JetResult("erasure", anchor, order, degree,
                             reason="explicit term-work cap exceeded",
                             precision_bits=bits,
                             stats={"precision_attempts": attempts,
                                    "max_live_terms": peak,
                                    "total_created_terms": total_terms,
                                    "total_amplitude_evaluations": total_amplitudes})
        result = _evaluate_once(circuit, anchor, order, cap, degree, bits, remaining)
        attempts += 1
        total_terms += result.stats.get("created_terms", 0)
        total_amplitudes += result.stats.get("amplitude_evaluations", 0)
        peak = max(peak, result.stats["max_live_terms"])
        result.stats["max_live_terms"] = peak
        result.stats["total_amplitude_evaluations"] = total_amplitudes
        result.stats["precision_attempts"] = attempts
        result.stats["total_created_terms"] = total_terms
        if not result.ok or all(x.radius <= eta for x in result.intervals):
            return result
        if 2 * bits > max_bits:
            result.status = "erasure"
            result.reason = "interval widths exceed tolerance at precision cap"
            result.intervals = ()
            return result
        bits *= 2


def cosine_family(pairs, alpha_pi=F(1, 8), phase_pi=F(1, 8), basis=0):
    """The manuscript's high-rotation-count family; D_eff=2, D_raw=4*pairs+2."""
    if pairs < 0:
        raise ValueError("nonnegative pair count required")
    n, paired, diagonal = 1 + 2 * pairs, [], []
    for j in range(pairs):
        u, v = 1 + 2 * j, 2 + 2 * j
        paired.extend((Rotation(Pauli(n, 1 << u), alpha_pi, 1),
                       Rotation(Pauli(n, 1 << u, 1 << v), alpha_pi, 1)))
        a, b, c = 1, 1 << u, 1 << v
        for mask, coefficient in ((a, 1), (b, 1), (c, 1),
                                  (a | b, -1), (a | c, -1), (b | c, -1),
                                  (a | b | c, 1)):
            diagonal.append(Rotation(Pauli(n, 0, mask), F(coefficient, 8)))
    return Circuit(n, ((Rotation(Pauli(n, 0, 1), phase_pi, 1),),
                       tuple(paired), tuple(diagonal)),
                   Pauli(n, 1), basis=basis, preparation=Word(n, (("H", 0),)))


def perturbed_family(pairs, offsets, basis=0):
    """Add constant angle offsets (in units of pi) to selected second rotations.

    ``offsets`` maps zero-based pair indices to Fractions.  There are at most
    2*len(offsets)+1 relative defects at every node and every derivative order.
    """
    circuit = cosine_family(pairs, basis=basis)
    paired = list(circuit.blocks[1])
    for j, offset in offsets.items():
        if not isinstance(j, int) or not 0 <= j < pairs:
            raise ValueError("invalid perturbed pair index")
        g = paired[2 * j + 1]
        paired[2 * j + 1] = Rotation(g.pauli, g.alpha_pi + F(offset), g.frequency)
    return Circuit(circuit.n, (circuit.blocks[0], tuple(paired), circuit.blocks[2]),
                   circuit.observable, circuit.basis, circuit.preparation, circuit.final)


def aliased_ghz(sign):
    """A degree-eight response with target sign hidden from one values-only grid.

    Both signs agree at all 16 half-shifted nodes, and their slopes there
    are opposite. At those anchors the relative rotations cost no defects.
    """
    if sign not in (-1, 1):
        raise ValueError("sign must be -1 or 1")
    offsets = (-1 if sign == 1 else 3, 1, 1, 1)
    block = tuple(Rotation(Pauli(4, 0, 1 << j), F(k, 16), 1)
                  for j, k in enumerate(offsets))
    prep = Word(4, (("H", 0), ("CX", 0, 1), ("CX", 0, 2), ("CX", 0, 3)))
    return Circuit(4, (block,), Pauli(4, 15), preparation=prep)
