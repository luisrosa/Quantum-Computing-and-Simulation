"""The prescribed-cut evaluator of M2A, Theorem 6.2.

Place code/controlled_contraction and code/weighted_quadratic on sys.path.
Prefix work and all suffix calls use separate explicit state caps. A cap
raises ResourceLimit and supplies no numerical value.
"""
from fractions import Fraction as F
from math import prod

from controlled_trellis import WeightedGaussianChart, contract_prefix
from algebra import C8, Phase, ZERO, bits, ceil_log2_positive, rank
from algorithms import (Block, Evaluation, ProductSum, ResourceLimit,
                        approximate_product)
from certificate_rationals import encode_rational


def _normalized_table(table, mass, regime):
    support = [j for j, x in enumerate(table) if x]
    if regime == "full" and len(support) != len(table):
        raise ValueError("full-support suffix contains a zero entry")
    if regime == "parity" and rank(tuple(j ^ support[0] for j in support)) < len(table).bit_length()-1:
        raise ValueError("a suffix parity is constant on its support")
    return Block(tuple(x / mass for x in table))


def _suffix_phase(plan, cut):
    start = plan["starts"][cut]
    n = plan["starts"][-1] - start
    upper, linear = [0] * n, [0] * n
    for mask in plan["phase"]:
        if mask & ((1 << start) - 1):
            continue
        indices = tuple(bits(mask >> start))
        if len(indices) == 1:
            linear[indices[0]] = 2
        else:
            i, j = indices
            upper[i] |= 1 << j
    return Phase(n, 0, tuple(linear), tuple(upper))


def evaluate_cut(chart: WeightedGaussianChart, cut: int, epsilon: F, *,
                 regime="parity", max_frontier_states=65536, max_transitions=1000000,
                 max_suffix_states=65536) -> Evaluation:
    """Merge a rational prefix and approximate each normalized constrained row."""
    if not isinstance(epsilon, (int, F)) or not 0 < epsilon <= 1:
        raise ValueError("epsilon must be an exact rational in (0, 1]")
    if regime not in ("parity", "full"):
        raise ValueError("regime must be parity or full")
    result = contract_prefix(chart, cut, max_frontier_states=max_frontier_states,
                             max_transitions=max_transitions)
    if result["status"] == "unresolved":
        raise ResourceLimit(result["reason"])
    stats = {"prefix_transitions": result["work"]["candidate_transitions_inspected"],
             "retained_rows": result["work"].get("retained_frontier_counts", []),
             "suffix_calls": 0, "suffix_work": []}
    cert = {"cut": cut, "suffix_precision": None, "suffix_certificates": []}
    if result["status"] == "exact":
        cert.update(method=result["reason"], mass_bound="0")
        return Evaluation(ZERO, True, F(0), cert, stats)

    plan, frontier = result["plan"], result["frontier"]
    tables = plan["tables"][cut:]
    masses = [sum(abs(x) for x in table) for table in tables]
    scalar = plan["scalar"] * prod(masses)
    bound = abs(scalar) * sum(abs(c) for c in frontier.values())
    cert["mass_bound"] = encode_rational(bound)
    if not tables or not frontier:
        cert["method"] = "exact frontier"
        return Evaluation(C8(scalar * frontier.get((0, 0), 0)), True, F(0), cert, stats)
    if bound <= epsilon:
        cert["method"] = "frontier smallness"
        return Evaluation(ZERO, False, bound, cert, stats)

    p = max(1, ceil_log2_positive(bound / epsilon))
    cert.update(method="exact prefix and independent suffix", suffix_precision=p)
    blocks = tuple(_normalized_table(table, mass, regime) for table, mass in zip(tables, masses))
    phase = _suffix_phase(plan, cut)
    future = plan["cuts"][cut]
    value, error = ZERO, F(0)
    for (syndrome, character), coefficient in frontier.items():
        rhs = tuple((syndrome >> i) & 1 for i in range(len(future.rows)))
        # Translate no probabilities. The syndrome remains an affine indicator.
        model = ProductSum(phase.add_bit(future.lift(character), 2), blocks,
                           constraints=future.rows, rhs=rhs)
        row = approximate_product(model, p, regime=regime, e=0, max_states=max_suffix_states)
        value += row.value * (scalar * coefficient)
        error += abs(scalar * coefficient) * row.error_bound
        stats["suffix_calls"] += 1
        stats["suffix_work"].append(row.stats)
        cert["suffix_certificates"].append(row.certificate)
    if error > epsilon:
        raise ArithmeticError("error budget exceeded")
    return Evaluation(value, error == 0, error, cert, stats)
