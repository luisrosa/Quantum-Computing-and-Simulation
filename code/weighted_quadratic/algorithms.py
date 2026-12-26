"""Structural contraction, cancellation, and recursive packing algorithms.

All exponential loops are the conditioning/syndrome/observation loops charged
in the manuscript.  Whole-domain enumeration appears only in the test oracle.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import product

from certificate_rationals import encode_rational
from algebra import (C8, ONE, ZERO, IPOW, Phase, AffineSpace, affine_hull, bits,
                     ceil_fraction, ceil_log2_positive, gauss_sum, image_rows,
                     inverse, kernel, matvec, parity, rank, row_basis, solve,
                     span_coordinates, xor_sum)


class ResourceLimit(RuntimeError):
    """A user-supplied experimental cap was reached; this is not an answer."""


@dataclass(frozen=True)
class Block:
    table: tuple[C8, ...]

    def __init__(self, table):
        table = tuple(C8(x) for x in table)
        if not table or len(table) & (len(table) - 1):
            raise ValueError("a binary table must have positive power-of-two length")
        object.__setattr__(self, "table", table)

    @property
    def k(self):
        return len(self.table).bit_length() - 1


@dataclass(frozen=True)
class ProductSum:
    phase: Phase
    blocks: tuple[Block, ...]
    scalar: C8 = ONE
    constraints: tuple[int, ...] = ()
    rhs: tuple[int, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "scalar", C8(self.scalar))
        if sum(b.k for b in self.blocks) != self.phase.n:
            raise ValueError("independent blocks must partition the declared coordinates")
        if len(self.constraints) != len(self.rhs):
            raise ValueError("one right-hand side bit is required per constraint")
        if any(r < 0 or r >> self.phase.n for r in self.constraints):
            raise ValueError("constraint outside coordinate domain")


@dataclass
class Evaluation:
    value: C8
    exact: bool
    error_bound: F
    certificate: dict = field(default_factory=dict)
    stats: dict = field(default_factory=dict)


def ranges(blocks):
    start = 0
    out = []
    for b in blocks:
        out.append(tuple(range(start, start + b.k)))
        start += b.k
    return tuple(out)


def embed(value: int, positions: tuple[int, ...]) -> int:
    return sum(((value >> j) & 1) << p for j, p in enumerate(positions))


def prepare_product(model: ProductSum) -> ProductSum:
    """Restrict supports to their affine hulls; do not assume full support."""
    scalar = model.scalar
    origin, columns, blocks = 0, [], []
    for block, positions in zip(model.blocks, ranges(model.blocks)):
        hull = affine_hull((j for j, w in enumerate(block.table) if w), block.k)
        if hull is None:
            return ProductSum(Phase.zero(0), (), ZERO)
        origin ^= embed(hull.origin, positions)
        table = tuple(block.table[hull.point(y)] for y in range(1 << len(hull.basis)))
        if not hull.basis:
            scalar *= table[0]
        else:
            blocks.append(Block(table))
            columns.extend(embed(v, positions) for v in hull.basis)
    phase = model.phase.restrict(origin, columns)
    rows = image_rows(model.constraints, columns)
    rhs = tuple(b ^ parity(r & origin) for r, b in zip(model.constraints, model.rhs))
    sol = solve(rows, rhs, phase.n)
    if sol is None:
        return ProductSum(Phase.zero(0), (), ZERO)
    basis = row_basis(rows)
    return ProductSum(phase, tuple(blocks), scalar, basis, tuple(parity(r & sol.origin) for r in basis))


def distribution_certificate(model: ProductSum, regime="parity", precision=40):
    """Rational upper mass and lower spread bounds from exact local tables."""
    if regime not in ("parity", "full"):
        raise ValueError("regime must be parity or full")
    mass = model.scalar.abs_bounds(precision)[1]
    eta = F(1, 2)
    for block in model.blocks:
        if regime == "full" and any(not x for x in block.table):
            raise ValueError("full-support cancellation requested for a table with zeros")
        bounds = [w.abs_bounds(precision) for w in block.table]
        total_hi = sum(hi for _, hi in bounds)
        mass *= total_hi
        if regime == "full":
            local = min(lo for lo, _ in bounds) / total_hi
        else:
            local = min(sum(bounds[z][0] for z in range(len(bounds)) if parity(ell & z) == b)
                        for ell in range(1, 1 << block.k) for b in (0, 1)) / total_hi
        if local <= 0:
            # Fixed-degree algebraic separation makes finite refinement enough.
            return distribution_certificate(model, regime, precision * 2)
        eta = min(eta, local)
    return mass, eta


@dataclass(frozen=True)
class PivotMinor:
    rows: tuple[int, ...]
    cols: tuple[int, ...]
    used_blocks: tuple[int, ...]
    terminated: bool

    @property
    def r(self):
        return len(self.rows)


def greedy_minor(polar: tuple[int, ...], block_positions, stop_at=None) -> PivotMinor:
    """Augment by a nonzero Schur entry in two previously unused blocks."""
    owner = {v: j for j, ps in enumerate(block_positions) for v in ps}
    I, J, used = [], [], set()
    while True:
        if stop_at is not None and len(I) >= stop_at:
            return PivotMinor(tuple(I), tuple(J), tuple(sorted(used)), False)
        M = tuple(sum(((polar[i] >> j) & 1) << k for k, j in enumerate(J)) for i in I)
        inv = inverse(M) if I else ()
        rem = [i for i in range(len(polar)) if owner[i] not in used]
        found = None
        for i in rem:
            ri = sum(((polar[i] >> j) & 1) << k for k, j in enumerate(J))
            # The current Schur residual need not be symmetric: both ordered
            # orientations must be searched before claiming maximality.
            for j in rem:
                if owner[i] == owner[j]:
                    continue
                cj = sum(((polar[t] >> j) & 1) << k for k, t in enumerate(I))
                residual = ((polar[i] >> j) & 1) ^ parity(ri & matvec(inv, cj))
                if residual:
                    found = i, j
                    break
            if found:
                break
        if found is None:
            return PivotMinor(tuple(I), tuple(J), tuple(sorted(used)), True)
        i, j = found
        I.append(i)
        J.append(j)
        used.update((owner[i], owner[j]))


def symmetric_completion(polar, block_positions, minor: PivotMinor):
    """Return remaining coordinate list and a rank-at-most-2r completion."""
    if not minor.terminated:
        raise ValueError("completion requires a maximal, not capped, minor")
    used = set(minor.used_blocks)
    rem = tuple(v for b, ps in enumerate(block_positions) if b not in used for v in ps)
    I, J = minor.rows, minor.cols
    M = tuple(sum(((polar[i] >> j) & 1) << k for k, j in enumerate(J)) for i in I)
    inv = inverse(M) if I else ()
    left = [sum(((polar[i] >> j) & 1) << k for k, j in enumerate(J)) for i in rem]
    right = [matvec(inv, sum(((polar[t] >> j) & 1) << k for k, t in enumerate(I))) for j in rem]
    L0 = [sum(parity(a & b) << j for j, b in enumerate(right)) for a in left]
    S = [L0[i] ^ sum(((L0[j] >> i) & 1) << j for j in range(len(rem))) for i in range(len(rem))]
    T = [0] * len(rem)
    # An alternating rank-2 pivot removes its two rows/columns.  Its upper
    # wedge term has rank one and stays within the same original block.
    while any(S):
        p = next(i for i, row in enumerate(S) if row)
        q = next(bits(S[p]))
        u = sum(((row >> p) & 1) << i for i, row in enumerate(S))
        v = sum(((row >> q) & 1) << i for i, row in enumerate(S))
        for i in range(len(S)):
            if (u >> i) & 1:
                T[i] ^= v
                S[i] ^= v
            if (v >> i) & 1:
                S[i] ^= u
    L = tuple(a ^ b for a, b in zip(L0, T))
    assert rank(L) <= 2 * minor.r
    assert all(((L[i] >> j) ^ (L[j] >> i)) & 1 == 0 for i in range(len(L)) for j in range(len(L)))
    return rem, L


def radical_free_phase(L):
    phase = Phase.from_polar(L)
    rad = kernel(L, len(L))
    rhs = []
    for v in rad:
        assert phase(v) % 2 == 0
        rhs.append(phase(v) // 2)
    ell = solve(rad, rhs, len(L)).origin
    return phase.add_bit(ell, 2)


def exact_product(model: ProductSum, *, max_states=None, prepared=False) -> Evaluation:
    model = model if prepared else prepare_product(model)
    if not model.scalar:
        return Evaluation(ZERO, True, F(0), {"method": "zero or inconsistent"})
    ps = ranges(model.blocks)
    minor = greedy_minor(model.phase.polar(), ps)
    rem, L = symmetric_completion(model.phase.polar(), ps, minor)
    FL = radical_free_phase(L)
    used = set(minor.used_blocks)
    used_positions = tuple(v for b, positions in enumerate(ps) if b in used for v in positions)
    to_rem = {v: i for i, v in enumerate(rem)}
    H = row_basis(L)
    DR = tuple(sum(((row >> p) & 1) << j for j, p in enumerate(rem)) for row in model.constraints)
    G = row_basis(H + DR)
    representatives = tuple(solve(G, [i == j for i in range(len(G))], len(rem)).origin for j in range(len(G)))
    stats = {"minor_rank": minor.r, "completion_rank": rank(L), "conditioned_bits": len(used_positions),
             "joint_syndrome_rank": len(G), "max_states": 1, "convolution_updates": 0,
             "conditioned_assignments": 0, "input_dimension": model.phase.n}
    if max_states is not None and (1 << len(used_positions)) > max_states:
        raise ResourceLimit("conditioning cap reached before evaluation")
    total = ZERO
    for xx in range(1 << len(used_positions)):
        x = embed(xx, used_positions)
        weight = ONE
        for j in used:
            local = sum(((x >> v) & 1) << k for k, v in enumerate(ps[j]))
            weight *= model.blocks[j].table[local]
        if not weight:
            continue
        stats["conditioned_assignments"] += 1
        base = model.phase(x)
        table = {0: ONE}
        for j, block in enumerate(model.blocks):
            if j in used:
                continue
            local_table = {}
            rpositions = tuple(to_rem[v] for v in ps[j])
            for z, w in enumerate(block.table):
                if not w:
                    continue
                global_z, rem_z = embed(z, ps[j]), embed(z, rpositions)
                local_phase = (model.phase(x ^ global_z) - base - FL(rem_z)) % 4
                syn = matvec(G, rem_z)
                local_table[syn] = local_table.get(syn, ZERO) + w * IPOW[local_phase]
            nxt = {}
            for a, wa in table.items():
                for b, wb in local_table.items():
                    nxt[a ^ b] = nxt.get(a ^ b, ZERO) + wa * wb
                    stats["convolution_updates"] += 1
            table = {s: w for s, w in nxt.items() if w}
            stats["max_states"] = max(stats["max_states"], len(table))
            if max_states is not None and len(table) > max_states:
                raise ResourceLimit("syndrome state cap reached; no answer returned")
        target = tuple(b ^ parity(row & x) for row, b in zip(model.constraints, model.rhs))
        subtotal = ZERO
        for syn, w in table.items():
            representative = xor_sum(representatives[j] for j in bits(syn))
            if all(parity(row & representative) == b for row, b in zip(DR, target)):
                subtotal += w * IPOW[FL(representative)]
        total += weight * IPOW[base] * subtotal
    return Evaluation(model.scalar * total, True, F(0), {"method": "symmetric completion and syndrome convolution"}, stats)


def approximate_product(model: ProductSum, p: int, *, regime="parity", eta=None, e=None, max_states=None) -> Evaluation:
    if p < 1:
        raise ValueError("p must be a positive integer")
    model = prepare_product(model)
    if not model.scalar:
        return Evaluation(ZERO, True, F(0), {"method": "zero or inconsistent"})
    mass, spread = distribution_certificate(model, regime)
    eta = spread if eta is None else F(eta)
    if eta <= 0 or eta > spread:
        raise ValueError("spread is not certified by the explicit tables")
    e = max(0, ceil_log2_positive(mass)) if e is None else int(e)
    if e < 0 or mass > (1 << e):
        raise ValueError("absolute-mass exponent is not certified")
    k = max((b.k for b in model.blocks), default=1)
    H0 = e + p + 1
    mult = 1 if regime == "full" else k
    arank = len(model.constraints)
    certificate = {"p": p, "e": e, "eta": encode_rational(eta), "mass_upper": encode_rational(mass), "regime": regime,
                   "block_dimension": k, "constraint_rank": arank}
    if arank >= F(mult * H0, 1) / eta:
        certificate["method"] = "linear compatibility smallness"
        return Evaluation(ZERO, False, F(1, 1 << p), certificate)
    cutoff = ceil_fraction(F(mult * H0, 1) / (eta * eta))
    minor = greedy_minor(model.phase.polar(), ranges(model.blocks), cutoff)
    if not minor.terminated:
        certificate.update(method="cross-cut smallness", minor_rank=minor.r, threshold=cutoff)
        return Evaluation(ZERO, False, F(1, 1 << p), certificate)
    result = exact_product(model, prepared=True, max_states=max_states)
    result.certificate.update(certificate)
    return result


@dataclass(frozen=True)
class Factor:
    rows: tuple[int, ...]
    table: tuple[C8, ...]
    offset: int = 0

    def __init__(self, rows, table, offset=0):
        rows, table = tuple(rows), tuple(C8(z) for z in table)
        if len(table) != 1 << len(rows):
            raise ValueError("factor table length does not match its observation")
        if offset < 0 or offset >> len(rows):
            raise ValueError("observation offset outside its domain")
        object.__setattr__(self, "rows", rows)
        object.__setattr__(self, "table", table)
        object.__setattr__(self, "offset", offset)

    def canonical(self, n):
        basis = row_basis(self.rows)
        coords = tuple(span_coordinates(basis, r, n) for r in self.rows)
        return Factor(basis, [self.table[matvec(coords, y) ^ self.offset] for y in range(1 << len(basis))])

    def restrict(self, origin, columns):
        return Factor(image_rows(self.rows, columns), self.table, self.offset ^ matvec(self.rows, origin)).canonical(len(columns))


@dataclass(frozen=True)
class WeightedSum:
    phase: Phase
    factors: tuple[Factor, ...]
    scalar: C8 = ONE

    def __post_init__(self):
        object.__setattr__(self, "scalar", C8(self.scalar))
        if any(r < 0 or r >> self.phase.n for f in self.factors for r in f.rows):
            raise ValueError("factor form outside the binary domain")


def canonical_weighted(model):
    return WeightedSum(model.phase, tuple(f.canonical(model.phase.n) for f in model.factors), model.scalar)


def recursive_packing(model: WeightedSum, p: int, eta, *, e=None, max_nodes=None) -> Evaluation:
    """General recursive theorem; mixed pruning may produce a nonzero approximation."""
    if p < 1:
        raise ValueError("p must be positive")
    eta = F(eta)
    if not 0 < eta <= 1:
        raise ValueError("attenuation gap must lie in (0,1]")
    model = canonical_weighted(model)
    scalar, factors = model.scalar, []
    for f in model.factors:
        # Constants have their own hypothesis: any modulus at most one is
        # allowed, even when it is larger than the nonconstant gap threshold.
        if all(z == f.table[0] for z in f.table):
            if not f.table[0].abs_le(1):
                raise ValueError("constant factor exceeds modulus one")
            scalar *= f.table[0]
            continue
        units = [z for z in f.table if z.norm_squared() == (F(1), F(0))]
        if units:
            unit = units[0]
            if any(z != unit for z in units):
                raise ValueError("distinct unattenuated phases violate the packing hypothesis")
            table = tuple(z * unit.conjugate() for z in f.table)
            scalar *= unit
        else:
            table = f.table
        if any(z != ONE and not z.abs_le(1 - eta) for z in table):
            raise ValueError("factor does not satisfy its certified attenuation gap")
        factors.append(Factor(f.rows, table))
    mass = scalar.abs_bounds()[1] * (1 << model.phase.n)
    if not mass:
        return Evaluation(ZERO, True, F(0), {"method": "zero scalar"})
    e = max(0, ceil_log2_positive(mass)) if e is None else int(e)
    if e < 0 or mass > (1 << e):
        raise ValueError("uncertified primal prefactor")
    stats = {"nodes": 0, "pruned": 0, "gauss_leaves": 0, "max_conditioning_dimension": 0,
             "initial_observation_rank": max((len(f.rows) for f in factors), default=0)}

    def recurse(phase, fs):
        stats["nodes"] += 1
        if max_nodes is not None and stats["nodes"] > max_nodes:
            raise ResourceLimit("recursive packing node cap reached; no answer returned")
        mult, nonconstant = ONE, []
        for f in fs:
            if all(z == f.table[0] for z in f.table):
                mult *= f.table[0]
            else:
                nonconstant.append(f)
        if not mult:
            return ZERO
        if not nonconstant:
            stats["gauss_leaves"] += 1
            return mult * gauss_sum(phase) / (1 << phase.n)
        r = max(len(f.rows) for f in nonconstant)
        threshold = ceil_fraction(F((1 << r) * (e + p + 1), 1) / eta)
        S, count = (), 0
        for f in nonconstant:
            if rank(S + f.rows) == len(S) + len(f.rows):
                S = row_basis(S + f.rows)
                count += 1
                if count >= threshold:
                    stats["pruned"] += 1
                    return ZERO
        stats["max_conditioning_dimension"] = max(stats["max_conditioning_dimension"], len(S))
        out = ZERO
        for y in range(1 << len(S)):
            sub = solve(S, [(y >> j) & 1 for j in range(len(S))], phase.n)
            child = tuple(f.restrict(sub.origin, sub.basis) for f in nonconstant)
            assert all(len(f.rows) < r for f in child)
            out += recurse(phase.restrict(sub.origin, sub.basis), child)
        return mult * out / (1 << len(S))

    mean = recurse(model.phase, tuple(factors))
    return Evaluation(scalar * (1 << model.phase.n) * mean, stats["pruned"] == 0,
                      F(0) if stats["pruned"] == 0 else F(1, 1 << p),
                      {"method": "recursive factor packing", "e": e, "p": p, "attenuation_gap": encode_rational(eta)}, stats)


def full_fourier(model: WeightedSum) -> ProductSum:
    """Full Fourier expansion and exact Gauss marginal; no history enumeration."""
    model = canonical_weighted(model)
    columns, blocks = [], []
    for factor in model.factors:
        k = len(factor.rows)
        blocks.append(Block([sum(((-1) ** parity(x & xi)) * factor.table[x] for x in range(1 << k)) / (1 << k)
                             for xi in range(1 << k)]))
        columns.extend(factor.rows)
    B = model.phase.polar()
    rad = kernel(B, model.phase.n)
    D = tuple(sum(parity(v & c) << j for j, c in enumerate(columns)) for v in rad)
    rho = tuple(((model.phase(v) - model.phase.constant) % 4) // 2 for v in rad)
    fiber = solve(D, rho, len(columns))
    if fiber is None:
        return ProductSum(Phase.zero(0), (), ZERO)
    twist0 = xor_sum(columns[j] for j in bits(fiber.origin))
    G0 = gauss_sum(model.phase.add_bit(twist0, 2))
    assert G0
    lifts = []
    for direction in fiber.basis:
        twist = xor_sum(columns[j] for j in bits(direction))
        lift = solve(B, [(twist >> j) & 1 for j in range(model.phase.n)], model.phase.n)
        assert lift is not None
        lifts.append(lift.origin)
    q = model.phase.with_constant(0).restrict(0, lifts).scaled(-1)
    character = sum(parity(twist0 & v) << j for j, v in enumerate(lifts))
    q = q.add_bit(character, -2)
    # The standard affine solver sets all free coordinates of its origin to
    # zero, so projection onto those coordinates extends q to the full space.
    free_index = {p: j for j, p in enumerate(fiber.free)}
    proj_columns = tuple(1 << free_index[p] if p in free_index else 0 for p in range(len(columns)))
    dual_phase = q.restrict(0, proj_columns)
    return ProductSum(dual_phase, tuple(blocks), model.scalar * G0, D, rho)


def redistribute_radical(model: WeightedSum):
    """Local i^ell redistribution followed by the common invisible quotient."""
    model = canonical_weighted(model)
    phase, factors, steps = model.phase, list(model.factors), 0
    for j, factor in enumerate(factors):
        for a, ell in enumerate(factor.rows):
            rad = kernel(phase.polar(), phase.n)
            if any(parity(ell & r) for r in rad):
                phase = phase.add_bit(ell)
                factors[j] = Factor(factor.rows, [z * IPOW[-((x >> a) & 1) % 4] for x, z in enumerate(factors[j].table)])
                steps += 1
    rad = kernel(phase.polar(), phase.n)
    if any((phase(r) - phase.constant) % 4 for r in rad):
        return WeightedSum(Phase.zero(0), (), ZERO), {"rank_increases": steps, "zero": True}
    span, complement = row_basis(rad), []
    for j in range(phase.n):
        e = 1 << j
        if rank(span + (e,)) > len(span):
            span = row_basis(span + (e,))
            complement.append(e)
    result = WeightedSum(phase.restrict(0, complement), tuple(f.restrict(0, complement) for f in factors), model.scalar * (1 << len(rad)))
    return result, {"rank_increases": steps, "invisible_quotient_dimension": len(rad), "zero": False}
