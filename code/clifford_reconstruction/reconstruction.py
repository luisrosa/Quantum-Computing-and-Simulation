"""Certified Fourier/Hermite reconstruction with explicit missing-node checks.

The rational least-squares weights are only a candidate.  An independently
recomputed interval residual certifies the final answer.  Matrix inversion is
never trusted as an exact inversion of transcendental Fourier entries.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as F

from weighted_quadratic.certificate_rationals import encode_rational
from .arithmetic import CI, RI, QC, exp_i_pi, i_power, solve_gaussian
from .evaluator import JetResult, certify_bandwidth, evaluate_jet
from .metadata import encode_metadata


@dataclass
class ReconstructionResult:
    status: str
    interval: RI | None = None
    reason: str = ""
    degree: int = 0
    nodes: int = 0
    order: int = 0
    erasures: int = 0
    certificate: dict = field(default_factory=dict)

    @property
    def sign(self):
        if self.interval is None:
            return None
        return 1 if self.interval.lo > 0 else -1 if self.interval.hi < 0 else None

    def as_dict(self):
        return encode_metadata({
                "status": self.status, "interval": self.interval.as_dict() if self.interval else None,
                "sign": self.sign, "reason": self.reason, "degree": self.degree,
                "nodes": self.nodes, "order": self.order, "erasures": self.erasures,
                "certificate": self.certificate})


def _matrix(degree, count, order, available, bits):
    rows, row_ids = [], []
    for j in available:
        theta_pi = F(2 * j + 1, count)
        for q in range(order + 1):
            rows.append([exp_i_pi(k * theta_pi, bits) * F(k, degree)**q
                         for k in range(-degree, degree + 1)])
            row_ids.append((j, q))
    return rows, row_ids


def verify_weights(degree, node_results, order, row_ids, weights, bits=96):
    """Verify arbitrary Gaussian-rational weights by interval substitution.

    Hypotheses: the supplied jets enclose the true real normalized derivatives;
    |E| <= 1 and E has Fourier degree <= degree.  These hypotheses are produced
    by reconstruct_circuit, or must be supplied by callers of this low-level API.
    """
    count = len(node_results)
    if not isinstance(degree, int) or degree <= 0 or not count:
        raise ValueError("positive degree and a nonempty grid required")
    if len(row_ids) != len(weights):
        raise ValueError("weight/row length mismatch")
    residuals = [CI.enclose(1, bits=bits) for _ in range(2 * degree + 1)]
    center, data_radius, norm1 = F(0), F(0), F(0)
    for (j, q), w in zip(row_ids, weights):
        if not (0 <= j < count and 0 <= q <= order and node_results[j].ok):
            raise ValueError("invalid weight row")
        theta_pi = F(2 * j + 1, count)
        datum_result = node_results[j]
        if (datum_result.anchor_pi != theta_pi or datum_result.order < q
                or datum_result.normalization_degree != degree or len(datum_result.intervals) <= q):
            raise ValueError("weight row refers to a mismatched jet")
        effective = (w * i_power(-q)).real
        datum = node_results[j].intervals[q]
        center += effective * datum.midpoint
        data_radius += abs(effective) * datum.radius
        norm1 += abs(effective)
        for index, k in enumerate(range(-degree, degree + 1)):
            entry = exp_i_pi(k * theta_pi, bits) * F(k, degree)**q
            residuals[index] = residuals[index] - entry * w
    residual = sum(z.abs_upper for z in residuals)
    # Exact rational interval accumulation avoids uncharged final-rounding error.
    enclosure = RI(center - data_radius - residual,
                   center + data_radius + residual, bits).intersect(-1, 1)
    return enclosure, residual, norm1


def reconstruct(degree, node_results, order=0, zeta=F(1, 1 << 30), max_bits=4096,
                *, residual_bits=None):
    """Hermite sufficient-condition reconstruction, with rational certificates.

    By default reject grids outside the sufficient erasure bound. If
    residual_bits is supplied, try one solve there, provided the surviving
    row count covers the modes. Certify by the actual residual and jet
    widths. The resulting interval may be broad. In both modes zeta
    bounds the Fourier residual alone.
    """
    if not isinstance(degree, int):
        raise ValueError("integral degree required")
    count, zeta = len(node_results), F(zeta)
    if degree < 0 or order < 0 or not count or zeta <= 0:
        raise ValueError("invalid reconstruction parameters")
    if residual_bits is not None and (not isinstance(residual_bits, int) or residual_bits < 8):
        raise ValueError("residual_bits must be an integer of at least eight")
    available = [j for j, result in enumerate(node_results) if result.ok]
    erased = count - len(available)
    attempted = []
    def fail(reason):
        return ReconstructionResult("erasure", reason=reason, degree=degree,
                                    nodes=count, order=order, erasures=erased,
                                    certificate={"attempted_bits": attempted})
    if degree == 0:
        if not available:
            return fail("constant response has no certified value")
        value = node_results[available[0]].intervals[0].intersect(-1, 1)
        return ReconstructionResult("ok", value, degree=0, nodes=count, order=order,
                                    erasures=erased, certificate={"constant_value_node": available[0]})
    d = 2 * degree + 1
    if count * (order + 1) < d:
        return fail("insufficient number of Hermite rows")
    kappa_squared = F(1, (order + 1)**(2 * order + 1))
    stable = F(erased * (order + 1) * d, count) <= kappa_squared / 2
    if not stable:
        if residual_bits is None:
            return fail("sufficient erasure condition is not met")
        if len(available) * (order + 1) < d:
            return fail("insufficient surviving Hermite rows for the residual attempt")
        if residual_bits > max_bits:
            return fail("requested residual precision exceeds explicit precision cap")
    for j in available:
        result = node_results[j]
        if (result.anchor_pi != F(2 * j + 1, count) or result.order < order
                or result.normalization_degree != degree or len(result.intervals) <= order):
            raise ValueError("node jets do not match the requested grid/normalization")
    bits = (max(64, zeta.denominator.bit_length() - zeta.numerator.bit_length() + 24)
            if stable else residual_bits)
    while bits <= max_bits and (stable or not attempted):
        attempted.append(bits)
        interval_matrix, row_ids = _matrix(degree, count, order, available, bits)
        matrix = [[z.midpoint for z in row] for row in interval_matrix]
        gram = [[sum((row[i].conjugate() * row[j] for row in matrix), QC())
                 for j in range(d)] for i in range(d)]
        try:
            vector = solve_gaussian(gram, [QC(1)] * d)
        except ArithmeticError:
            bits *= 2
            continue
        weights = [sum((z * v for z, v in zip(row, vector)), QC()).conjugate()
                   for row in matrix]
        enclosure, residual, norm1 = verify_weights(degree, node_results, order,
                                                    row_ids, weights, bits)
        # Only the stable-grid guarantee includes a uniform noise bound.
        # The opt-in attempt uses the actual weighted input radii instead.
        noise_factor_squared = F(2 * d * (order + 1), 1) / kappa_squared
        if residual <= zeta and (not stable or norm1**2 <= noise_factor_squared):
            certificate = {
                "arithmetic_bits": bits,
                "attempted_bits": attempted,
                "regime": "stable_grid" if stable else "verified_residual",
                "residual_bound": encode_rational(residual),
                "data_error_multiplier": encode_rational(norm1),
                "kappa_squared": encode_rational(kappa_squared),
                "rows": [list(x) for x in row_ids],
                "weights": [[encode_rational(w.real), encode_rational(w.imag)] for w in weights],
                "coefficient_bound": "abs(c_k) <= 1",
                "method": "rational weights plus outward Fourier residual",
            }
            return ReconstructionResult("ok", enclosure, degree=degree, nodes=count,
                                        order=order, erasures=erased, certificate=certificate)
        bits *= 2
    return fail("reconstruction residual or conditioning not certified within precision cap"
                if stable else "single residual attempt failed to certify reconstruction")


def reconstruct_circuit(circuit, nodes=None, order=0, cap=0,
                        eta=F(1, 1 << 30), zeta=F(1, 1 << 30),
                        max_bits=4096, max_terms=None, *, residual_bits=None):
    """Complete syntax-to-certificate pipeline; no externally guessed degree."""
    bandwidth = certify_bandwidth(circuit)
    degree = bandwidth.degree
    if degree == 0:
        jets = [evaluate_jet(circuit, F(0), 0, cap, 1, eta, max_bits, max_terms)]
        result = reconstruct(0, jets, 0, zeta, max_bits, residual_bits=residual_bits)
    else:
        count = nodes if nodes is not None else (2 * degree + order + 1) // (order + 1)
        if not isinstance(count, int) or count <= 0:
            raise ValueError("positive integral node count required")
        jets = [evaluate_jet(circuit, F(2 * j + 1, count), order, cap, degree,
                             eta, max_bits, max_terms) for j in range(count)]
        result = reconstruct(degree, jets, order, zeta, max_bits, residual_bits=residual_bits)
    result.certificate["bandwidth"] = encode_metadata({
        "degree": bandwidth.degree, "raw_degree": bandwidth.raw_degree,
        "constant_folded_blocks": bandwidth.constant_folded_blocks,
        "final_relative_bound": bandwidth.final_relative_bound,
    })
    return result, jets
