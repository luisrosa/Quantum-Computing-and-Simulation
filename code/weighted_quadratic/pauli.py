"""Ordered signed-Pauli input, grouped closure, and resolving-space readout.

Input axes are explicit signed Hermitian Pauli labels.  An elementary-gate
Clifford tableau frontend is not claimed by this package.  Such a frontend
can supply precisely these polynomial-size rotation records.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from algebra import (C8, ONE, ZERO, IPOW, LAMBDA, Phase, affine_hull, bits,
                     gauss_sum, image_rows, kernel, matvec, parity, rank,
                     row_basis, solve, span_coordinates, xor_sum)
from algorithms import Evaluation, Factor, ResourceLimit, WeightedSum


@dataclass(frozen=True)
class Pauli:
    n: int
    x: int
    z: int
    exponent: int

    def __post_init__(self):
        if self.x < 0 or self.z < 0 or self.x >> self.n or self.z >> self.n:
            raise ValueError("Pauli label outside qubit register")
        if (self.exponent - parity(self.x & self.z)) % 2:
            raise ValueError("axis/target must be Hermitian")
        object.__setattr__(self, "exponent", self.exponent % 4)

    @classmethod
    def canonical(cls, n, x, z, sign=1):
        if sign not in (-1, 1):
            raise ValueError("Hermitian sign must be +1 or -1")
        return cls(n, x, z, (x & z).bit_count() + (2 if sign == -1 else 0))

    def symplectic(self, other):
        return parity((self.x & other.z) ^ (self.z & other.x))


@dataclass(frozen=True)
class PauliData:
    phase: Phase
    alpha: tuple[tuple[int, int], ...]
    gamma: tuple[tuple[int, int], ...]
    impossible: bool = False


def compose_forms(forms, origin, columns):
    return tuple((sum(parity(mask & v) << j for j, v in enumerate(columns)), b ^ parity(mask & origin))
                 for mask, b in forms)


def extract_pauli(axes: tuple[Pauli, ...], target: Pauli, input_word=0) -> PauliData:
    """Polynomial construction of the exact endpoint-compatible path data."""
    m, n = len(axes), target.n
    if any(p.n != n for p in axes) or input_word < 0 or input_word >> n:
        raise ValueError("inconsistent Pauli input dimensions")
    A = tuple(sum(((p.x >> j) & 1) << i for i, p in enumerate(axes)) for j in range(n))
    endpoint = solve(A, [(target.x >> j) & 1 for j in range(n)], m)
    if endpoint is None:
        return PauliData(Phase.zero(0), (), (), True)
    C = tuple(sum(p.symplectic(axes[j]) << j for j in range(i + 1, m)) for i, p in enumerate(axes))
    s = tuple(p.symplectic(target) for p in axes)
    q = Phase(m, target.exponent + 2 * parity(target.z & input_word),
              tuple(1 + p.exponent + 2 * parity(p.z & target.x) + 2 * parity(p.z & input_word) for p in axes),
              tuple(sum(parity(p.z & axes[j].x) << j for j in range(i + 1, m)) for i, p in enumerate(axes)))
    alpha = compose_forms(tuple((1 << i, 0) for i in range(m)), endpoint.origin, endpoint.basis)
    gamma = compose_forms(tuple(zip(C, s)), endpoint.origin, endpoint.basis)
    return PauliData(q.restrict(endpoint.origin, endpoint.basis), alpha, gamma)


@dataclass(frozen=True)
class GroupedPauli:
    phase: Phase
    h0: int
    unaries: tuple[tuple[int, int, int], ...]  # form, multiplicity, offset
    planes: tuple[tuple[tuple[int, ...], int], ...]  # observation basis, forbidden point
    impossible: bool = False
    eliminated_dimensions: int = 0

    def weighted(self):
        if self.impossible:
            return WeightedSum(Phase.zero(0), (), ZERO)
        factors = [Factor((ell,), (LAMBDA ** (a * off), LAMBDA ** (a * (off ^ 1))))
                   for ell, a, off in self.unaries]
        factors += [Factor(rows, [0 if y == forbidden else 1 for y in range(4)]) for rows, forbidden in self.planes]
        return WeightedSum(self.phase, tuple(factors), LAMBDA ** self.h0)


def grouped_closure(data: PauliData) -> GroupedPauli:
    """Intersect common-row-space domains before imposing affine hulls."""
    if data.impossible:
        return GroupedPauli(Phase.zero(0), 0, (), (), True)
    phase, alpha, gamma = data.phase, data.alpha, data.gamma
    initial_dimension = phase.n
    while True:
        groups = {}
        for a, g in zip(alpha, gamma):
            U = row_basis((a[0], g[0]))
            groups.setdefault(U, []).append((a, g))
        equations, right, domains = [], [], {}
        for U, events in groups.items():
            coords = [(span_coordinates(U, a[0], phase.n), a[1], span_coordinates(U, g[0], phase.n), g[1]) for a, g in events]
            allowed = tuple(y for y in range(1 << len(U))
                            if all(not ((parity(am & y) ^ ac) and not (parity(gm & y) ^ gc)) for am, ac, gm, gc in coords))
            hull = affine_hull(allowed, len(U))
            if hull is None:
                return GroupedPauli(Phase.zero(0), 0, (), (), True, initial_dimension)
            domains[U] = allowed
            for relation in kernel(hull.basis, len(U)):
                equations.append(xor_sum(U[j] for j in bits(relation)))
                right.append(parity(relation & hull.origin))
        sol = solve(equations, right, phase.n)
        if sol is None:
            return GroupedPauli(Phase.zero(0), 0, (), (), True, initial_dimension)
        if len(sol.basis) == phase.n:
            break
        alpha = compose_forms(alpha, sol.origin, sol.basis)
        gamma = compose_forms(gamma, sol.origin, sol.basis)
        phase = phase.restrict(sol.origin, sol.basis)
    planes = []
    for U, allowed in domains.items():
        if len(allowed) != 1 << len(U):
            assert len(U) == 2 and len(allowed) == 3
            forbidden = next(y for y in range(4) if y not in allowed)
            planes.append((U, forbidden))
    h0, counts = 0, {}
    for mask, offset in gamma:
        if not mask:
            h0 += offset
        else:
            counts.setdefault(mask, [0, 0])[offset] += 1
    unaries = []
    for mask, (a, b) in sorted(counts.items()):
        h0 += min(a, b)
        if a != b:
            unaries.append((mask, abs(a - b), int(b > a)))
    return GroupedPauli(phase, h0, tuple(unaries), tuple(planes), False, initial_dimension - phase.n)


def resolve_grouped(grouped: GroupedPauli, S, *, max_slices=None):
    """Exact affine-slice evaluator for a verified resolving subspace."""
    if grouped.impossible:
        return Evaluation(ZERO, True, F(0), {"method": "empty grouped closure"})
    S = row_basis(S)
    if any(rank(S + (ell,)) > len(S) for ell, _, _ in grouped.unaries):
        raise ValueError("conditioning does not fix every unbalanced form")
    if any(rank(S + rows) == len(S) + 2 for rows, _ in grouped.planes):
        raise ValueError("conditioning misses a constraint plane")
    if max_slices is not None and (1 << len(S)) > max_slices:
        raise ResourceLimit("resolving-space cap reached; no answer returned")
    model = grouped.weighted()
    total, leaves, empty = ZERO, 0, 0
    for value in range(1 << len(S)):
        slice_ = solve(S, [(value >> j) & 1 for j in range(len(S))], model.phase.n)
        phase = model.phase.restrict(slice_.origin, slice_.basis)
        constant, rows, rhs = ONE, [], []
        impossible = False
        for factor in model.factors:
            f = factor.restrict(slice_.origin, slice_.basis)
            if all(z == f.table[0] for z in f.table):
                constant *= f.table[0]
            else:
                # The nonconstant factors are three-point indicators restricted
                # to lines.  Their support is exactly an affine point or line.
                assert len(f.rows) <= 1 and all(z in (ZERO, ONE) for z in f.table)
                allowed = [j for j, z in enumerate(f.table) if z]
                if not allowed:
                    impossible = True
                    break
                if len(allowed) == 1:
                    rows.extend(f.rows)
                    rhs.extend((allowed[0] >> j) & 1 for j in range(len(f.rows)))
        sub = None if impossible or not constant else solve(rows, rhs, phase.n)
        if sub is None:
            empty += 1
            continue
        leaves += 1
        total += constant * gauss_sum(phase.restrict(sub.origin, sub.basis))
    return Evaluation(model.scalar * total, True, F(0), {"method": "resolving affine slices"},
                      {"conditioning_dimension": len(S), "gauss_slices": leaves, "empty_slices": empty})


def specialized_packing(grouped: GroupedPauli, p: int, *, max_slices=None):
    if p < 1:
        raise ValueError("p must be positive")
    if grouped.impossible:
        return Evaluation(ZERO, True, F(0), {"method": "empty grouped closure"})
    e = max(0, grouped.phase.n - grouped.h0 // 2)
    spaces = [(ell,) for ell, _, _ in grouped.unaries] + [U for U, _ in grouped.planes]
    S = ()
    for U in spaces:
        if rank(S + U) == len(S) + len(U):
            S = row_basis(S + U)
            t = len(S)
            if (1 << (e + p)) * 7**t <= 8**t:
                return Evaluation(ZERO, False, F(1, 1 << p),
                                  {"method": "Pauli packing envelope", "e": e, "p": p, "packing_dimension": t})
    result = resolve_grouped(grouped, S, max_slices=max_slices)
    result.certificate.update(e=e, p=p)
    return result
