#!/usr/bin/env python3
"""Exact fixed-table cubic charts and a monotone polynomial preprocessor.

Standard library only. All scalar arithmetic is Fraction; all Boolean algebra is
in F_2[x]/(x_i^2-x_i). This is a research reference implementation, not a universal
polynomial-time quantum simulator. It returns an exact reduced chart, which may
still need exponential evaluation. Run --check for bounded exact diagnostics.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction
import json
from pathlib import Path
import random


Poly = frozenset[int]  # monomial variable masks; mask 0 denotes the constant 1


def add(*polys: Poly) -> Poly:
    out: set[int] = set()
    for p in polys:
        out.symmetric_difference_update(p)
    return frozenset(out)


def mul(p: Poly, q: Poly) -> Poly:
    out: set[int] = set()
    for a in p:
        for b in q:
            v = a | b
            if v in out:
                out.remove(v)
            else:
                out.add(v)
    return frozenset(out)


def bits(mask: int):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask ^= v


def gf2_rank(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)


def inverse(rows: list[int]) -> list[int]:
    n = len(rows)
    aug = [r | (1 << (n + i)) for i, r in enumerate(rows)]
    for c in range(n):
        p = next(i for i in range(c, n) if (aug[i] >> c) & 1)
        aug[p], aug[c] = aug[c], aug[p]
        for i in range(n):
            if i != c and (aug[i] >> c) & 1:
                aug[i] ^= aug[c]
    return [r >> n for r in aug]


@dataclass(frozen=True)
class Affine:
    mask: int = 0
    const: int = 0

    def polynomial(self) -> Poly:
        return frozenset(([0] if self.const else []) + [1 << i for i in bits(self.mask)])

    def value(self, x: int) -> int:
        return (self.mask & x).bit_count() % 2 ^ self.const

    def compose(self, images: list[Affine]) -> Affine:
        mask, const = 0, self.const
        for i in bits(self.mask):
            mask ^= images[i].mask
            const ^= images[i].const
        return Affine(mask, const)


Factor = tuple[Affine, Affine, Affine]


def factor_poly(f: Factor) -> Poly:
    return mul(mul(f[0].polynomial(), f[1].polynomial()), f[2].polynomial())


def substitute(p: Poly, images: list[Affine]) -> Poly:
    out = frozenset()
    for monomial in p:
        term = frozenset({0})
        for i in bits(monomial):
            term = mul(term, images[i].polynomial())
        out = add(out, term)
    return out


def quadratic_rank(p: Poly, n: int) -> int:
    rows = [0] * n
    for m in p:
        if m.bit_count() == 2:
            i, j = list(bits(m))
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
        elif m.bit_count() > 2:
            raise ValueError("phase is not quadratic")
    r = gf2_rank(rows)
    assert r % 2 == 0
    return r


@dataclass(frozen=True)
class Chart:
    n: int
    q: Poly
    factors: tuple[Factor, ...]
    kappa: Fraction = Fraction(1)

    def validate(self) -> None:
        assert self.n >= 0 and all(0 <= m < (1 << self.n) for m in self.q)
        quadratic_rank(self.q, self.n)
        for f in self.factors:
            assert len(f) == 3
            assert all(0 <= a.mask < (1 << self.n) and a.const in (0, 1) for a in f)

    def mass(self) -> Fraction:
        r = quadratic_rank(self.q, self.n)
        return abs(self.kappa) * (2 ** (self.n - r // 2)) * Fraction(5, 2) ** len(self.factors)

    def affine_substitute(self, images: list[Affine], new_n: int) -> Chart:
        assert len(images) == self.n
        return Chart(new_n, substitute(self.q, images),
                     tuple(tuple(a.compose(images) for a in f) for f in self.factors), self.kappa)

    def exact_sum(self, max_n: int = 20) -> Fraction:
        if self.n > max_n:
            raise ValueError("explicit diagnostic sum exceeds its dimension cap")
        p = self.q
        for f in self.factors:
            p = add(p, factor_poly(f))
        total = 0
        for x in range(1 << self.n):
            phase = sum((x & m) == m for m in p) % 2
            total += 1 - 2 * phase
        return self.kappa * total


def restrict_equation(chart: Chart, equation: Affine) -> Chart:
    """Substitute an equation ALREADY justified in the represented sum.

    The caller certifies equation(x)=0. This function does not claim that adding
    an arbitrary constraint preserves an unconstrained chart's target.
    """
    if not equation.mask:
        return chart if equation.const == 0 else Chart(0, frozenset(), (), Fraction(0))
    p = equation.mask.bit_length() - 1
    images: list[Affine] = []
    for i in range(chart.n):
        if i == p:
            mask = 0
            for j in bits(equation.mask ^ (1 << p)):
                mask ^= 1 << (j - (j > p))
            images.append(Affine(mask, equation.const))
        else:
            images.append(Affine(1 << (i - (i > p))))
    return chart.affine_substitute(images, chart.n - 1)


def fuse_dependency(chart: Chart) -> tuple[Chart, dict] | None:
    """Find a dependence among top cubic tensors by sparse Gaussian elimination."""
    pivots: dict[int, tuple[set[int], int]] = {}
    polys = [factor_poly(f) for f in chart.factors]
    for j, p in enumerate(polys):
        row = {m for m in p if m.bit_count() == 3}
        combo = 1 << j
        while row:
            pivot = max(row)
            if pivot not in pivots:
                pivots[pivot] = (row, combo)
                break
            other, witness = pivots[pivot]
            row = row ^ other
            combo ^= witness
        if not row:
            selected = list(bits(combo))
            correction = add(*(polys[i] for i in selected))
            assert all(m.bit_count() <= 2 for m in correction)
            out = replace(chart, q=add(chart.q, correction),
                          factors=tuple(f for i, f in enumerate(chart.factors) if not (combo >> i) & 1))
            return out, {"move": "cubic_dependency", "removed": len(selected),
                         "correction_rank": quadratic_rank(correction, chart.n)}
    return None


def fuse_shared_pair(chart: Chart) -> tuple[Chart, dict] | None:
    """Use g(a,b,c)g(a,b,d)=g(a,b,c+d), including affine offsets."""
    seen: dict[tuple[tuple[int, int], ...], tuple[int, Affine]] = {}
    for j, f in enumerate(chart.factors):
        for remaining in range(3):
            pair = tuple(sorted((a.mask, a.const) for i, a in enumerate(f) if i != remaining))
            if pair in seen:
                k, c = seen[pair]
                if k != j:
                    a, b = (Affine(*v) for v in pair)
                    d = f[remaining]
                    new = (a, b, Affine(c.mask ^ d.mask, c.const ^ d.const))
                    factors = tuple(v for i, v in enumerate(chart.factors) if i not in (j, k)) + (new,)
                    return replace(chart, factors=factors), {"move": "shared_pair_fusion", "removed": 1}
            else:
                seen[pair] = (j, f[remaining])
    return None


def eliminate_hidden_bit(chart: Chart) -> tuple[Chart, dict] | None:
    """Sum one direction unseen by all gate observations, using exact quadratic algebra."""
    if not chart.n:
        return None
    rows: list[int] = []
    for f in chart.factors:
        for a in f:
            if gf2_rank(rows + [a.mask]) > len(rows):
                rows.append(a.mask)
    observed_rank = len(rows)
    if observed_rank == chart.n:
        return None
    for i in range(chart.n):
        if gf2_rank(rows + [1 << i]) > len(rows):
            rows.append(1 << i)
    # y = rows*x; all observation rows lie in the span of the first observed_rank rows.
    images = [Affine(r) for r in inverse(rows)]
    moved = chart.affine_substitute(images, chart.n)
    last = 1 << (chart.n - 1)
    assert all(not (a.mask & last) for f in moved.factors for a in f)
    q0 = frozenset(m for m in moved.q if not m & last)
    derivative = frozenset(m ^ last for m in moved.q if m & last)
    assert all(m.bit_count() <= 1 for m in derivative)
    linear = 0
    for m in derivative:
        linear ^= m
    eq = Affine(linear, int(0 in derivative))
    reduced = Chart(chart.n - 1, q0, moved.factors, 2 * chart.kappa)
    out = restrict_equation(reduced, eq)
    return out, {"move": "hidden_quadratic_sum", "observed_rank": observed_rank,
                 "constraint_rank": int(bool(linear)), "zero": out.kappa == 0}


def simplify(chart: Chart, verify_small: bool = False) -> tuple[Chart, list[dict]]:
    """Polynomial preprocessing; an unsolved residual chart is an allowed result."""
    chart.validate()
    ledger: list[dict] = []
    original_potential = chart.n + len(chart.factors)
    while chart.kappa:
        # Blind directions first expose useful constraints, including in the one-layer family.
        candidate = eliminate_hidden_bit(chart)
        if candidate is None:
            candidate = fuse_dependency(chart)
        if candidate is None:
            candidate = fuse_shared_pair(chart)
        if candidate is None:
            break
        out, info = candidate
        out.validate()
        before, after = chart.mass(), out.mass()
        assert after <= before
        assert out.n + len(out.factors) < chart.n + len(chart.factors)
        if verify_small and chart.n <= 14:
            assert out.exact_sum() == chart.exact_sum()
        if info["move"] == "hidden_quadratic_sum" and out.kappa:
            assert after == before
        info.update(n_before=chart.n, n_after=out.n, s_before=len(chart.factors),
                    s_after=len(out.factors), mass_before=str(before), mass_after=str(after))
        ledger.append(info)
        chart = out
    assert len(ledger) <= original_potential
    if chart.kappa:
        assert chart.n <= 3 * len(chart.factors)
        assert fuse_dependency(chart) is None
    return chart, ledger


def compile_circuit(n_wires: int, gates: list[tuple], parity: int,
                    input_bits: int = 0) -> tuple[Chart, dict]:
    """Exact H,Z,CZ,CCZ circuit -> doubled-history fixed-g scalar chart.

    Input and output basis are computational. parity encodes a selected product
    of output Z operators. Gate tuples are ('H', i), ('CZ', i, j), etc.
    """
    assert 0 <= parity < (1 << n_wires) and 0 <= input_bits < (1 << n_wires)
    live = [Affine(0, (input_bits >> i) & 1) for i in range(n_wires)]
    t = 0
    q = frozenset()
    factors: list[Factor] = []
    for gate in gates:
        kind, *indices = gate
        assert all(0 <= i < n_wires for i in indices)
        assert len(set(indices)) == len(indices)
        if kind == "H" and len(indices) == 1:
            i = indices[0]
            seed = Affine(1 << t)
            q = add(q, mul(live[i].polynomial(), seed.polynomial()))
            live[i] = seed
            t += 1
        elif kind == "Z" and len(indices) == 1:
            q = add(q, live[indices[0]].polynomial())
        elif kind == "CZ" and len(indices) == 2:
            q = add(q, mul(live[indices[0]].polynomial(), live[indices[1]].polynomial()))
        elif kind == "CCZ" and len(indices) == 3:
            factors.append(tuple(live[i] for i in indices))
        else:
            raise ValueError(f"unsupported gate: {gate!r}")
    live_mask = 0
    for a in live:
        live_mask |= a.mask
    hidden = [i for i in range(t) if not (live_mask >> i) & 1]
    hidden_position = {i: j for j, i in enumerate(hidden)}
    d = len(hidden)
    first = [Affine(1 << i) for i in range(t)]
    shifted = [Affine((1 << i) ^ ((1 << (t + hidden_position[i])) if i in hidden_position else 0))
               for i in range(t)]
    joint_q = add(substitute(q, first), substitute(q, shifted))
    for i in bits(parity):
        joint_q = add(joint_q, live[i].compose(first).polynomial())
    joint_factors = tuple(tuple(a.compose(images) for a in f)
                          for images in (first, shifted) for f in factors)
    chart = Chart(t + d, joint_q, joint_factors, Fraction(1, 2 ** t))
    chart.validate()
    assert quadratic_rank(joint_q, t + d) == 2 * d
    assert chart.mass() == Fraction(5, 2) ** (2 * len(factors))
    return chart, {"hadamards": t, "endpoint_kernel_dimension": d,
                   "ccz": len(factors), "joint_quadratic_rank": 2 * d}


def circuit_expectation_direct(n_wires: int, gates: list[tuple], parity: int,
                               input_bits: int = 0) -> Fraction:
    """Small-test exact statevector, stored as integer numerators / 2^(t/2)."""
    if n_wires > 12:
        raise ValueError("diagnostic statevector exceeds qubit cap")
    state = [0] * (1 << n_wires)
    state[input_bits] = 1
    t = 0
    for kind, *indices in gates:
        if kind == "H":
            bit = 1 << indices[0]
            for a in range(1 << n_wires):
                if not a & bit:
                    b = a | bit
                    state[a], state[b] = state[a] + state[b], state[a] - state[b]
            t += 1
        else:
            mask = sum(1 << i for i in indices)
            for a in range(1 << n_wires):
                if a & mask == mask:
                    state[a] = -state[a]
    assert sum(v * v for v in state) == 2 ** t
    return Fraction(sum((1 - 2 * ((a & parity).bit_count() % 2)) * v * v
                        for a, v in enumerate(state)), 2 ** t)


def canonical_fourier(chart: Chart) -> dict:
    """Construct D*xi=c, quadratic q(xi), scalar gamma, without enumerating xi.

    Each g contributes its fixed eight-entry Walsh table w. Gaussian elimination
    treats all frequency variables as symbolic external bits. Affine constraints
    stay explicit; they never replace the independent product reference law.
    """
    n = chart.n
    p = chart.q
    for j, factor in enumerate(chart.factors):
        for k, a in enumerate(factor):
            freq = 1 << (n + 3 * j + k)
            p = add(p, mul(a.polynomial(), frozenset({freq})))
    active = list(range(n))
    gamma = chart.kappa
    equations: list[Affine] = []
    while active:
        internal_mask = sum(1 << i for i in active)
        edge = next((m for m in sorted(p) if m.bit_count() == 2 and m & internal_mask == m), None)
        if edge is not None:
            i, j = list(bits(edge))
            ib, jb = 1 << i, 1 << j
            qi = frozenset(m ^ ib for m in p if m & ib and not m & jb)
            qj = frozenset(m ^ jb for m in p if m & jb and not m & ib)
            rest = frozenset(m for m in p if not m & (ib | jb))
            p = add(rest, mul(qi, qj))
            gamma *= 2
            active.remove(i)
            active.remove(j)
        else:
            i = active.pop()
            ib = 1 << i
            deriv = frozenset(m ^ ib for m in p if m & ib)
            p = frozenset(m for m in p if not m & ib)
            mask = 0
            for m in deriv:
                mask ^= m
            assert not mask & internal_mask
            equations.append(Affine(mask >> n, int(0 in deriv)))
            gamma *= 2
    assert all(not m & ((1 << n) - 1) for m in p)
    dual = frozenset(m >> n for m in p)
    assert all(m.bit_count() <= 2 for m in dual)
    return {"gamma": gamma, "q": dual, "constraints": equations,
            "blocks": len(chart.factors)}


def evaluate_fourier(data: dict, max_blocks: int = 4) -> Fraction:
    s = data["blocks"]
    if s > max_blocks:
        raise ValueError("diagnostic Fourier sum exceeds block cap")
    out = Fraction(0)
    for xi in range(1 << (3 * s)):
        if any(eq.value(xi) for eq in data["constraints"]):
            continue
        weight = Fraction(1)
        for j in range(s):
            v = (xi >> (3 * j)) & 7
            weight *= Fraction(3, 4) if v == 0 else Fraction((-1) ** (v.bit_count() + 1), 4)
        phase = sum((xi & m) == m for m in data["q"]) % 2
        out += (1 - 2 * phase) * weight
    return data["gamma"] * out


def run_checks() -> dict:
    rng = random.Random(20261208)
    x, y, z, w = [Affine(1 << i) for i in range(4)]
    one = Affine(0, 1)
    examples = [
        ("rank_two_sharp", Chart(2, frozenset({3}), ((x, y, one),), Fraction(1, 4)), Fraction(4, 5)),
        ("same_rowspace_sharp", Chart(3, frozenset({3}), ((x, y, z), (x, y, Affine(4, 1))), Fraction(1, 8)), Fraction(8, 25)),
        ("identical_pair", Chart(3, frozenset(), ((x, y, z), (x, y, z)), Fraction(1, 8)), Fraction(4, 25)),
        ("distinct_space_relation", Chart(4, frozenset(), ((x, y, z), (x, y, w), (x, y, Affine(12))), Fraction(1, 16)), Fraction(8, 125)),
    ]
    output: dict = {"seed": 20261208, "exact_examples": [], "random_charts": 0,
                   "random_circuits": 0, "fourier_checks": 0, "one_layer_cases": []}
    for name, chart, ratio in examples:
        out, info = fuse_dependency(chart)
        assert out.mass() / chart.mass() == ratio
        assert chart.exact_sum() == out.exact_sum() == 1
        final, ledger = simplify(chart, verify_small=True)
        assert final.n == 0 and final.exact_sum() == 1
        output["exact_examples"].append({"name": name, "mass_ratio": str(ratio), "moves": ledger})
    shared = Chart(4, frozenset(), ((x, y, z), (x, y, w)), Fraction(1, 16))
    fused, _ = fuse_shared_pair(shared)
    assert fused.mass() / shared.mass() == Fraction(2, 5)
    assert shared.exact_sum() == fused.exact_sum() == Fraction(3, 4)
    output["shared_pair_fusion"] = {"mass_ratio": "2/5", "value": "3/4"}
    for _ in range(120):
        n = rng.randrange(1, 8)
        q = frozenset(m for m in range(1 << n) if m.bit_count() <= 2 and rng.randrange(2))
        facs = tuple(tuple(Affine(rng.randrange(1 << n), rng.randrange(2)) for _ in range(3))
                     for _ in range(rng.randrange(7)))
        chart = Chart(n, q, facs, Fraction(1, 2 ** n))
        final, ledger = simplify(chart, verify_small=True)
        assert chart.exact_sum() == final.exact_sum()
        assert abs(chart.exact_sum()) <= chart.mass()
        output["random_charts"] += 1
        # An independently checked supplied restriction, with its own target sum.
        eq = Affine(rng.randrange(1 << n), rng.randrange(2))
        restricted = restrict_equation(chart, eq)
        assert restricted.mass() <= chart.mass()
        p = chart.q
        for f in chart.factors:
            p = add(p, factor_poly(f))
        direct = chart.kappa * sum(1 - 2 * (sum((v & m) == m for m in p) % 2)
                                   for v in range(1 << n) if not eq.value(v))
        assert restricted.exact_sum() == direct
        if len(facs) <= 2:
            assert evaluate_fourier(canonical_fourier(chart)) == chart.exact_sum()
            output["fourier_checks"] += 1
    for _ in range(90):
        nw = rng.randrange(1, 5)
        gates: list[tuple] = []
        h_count = 0
        for __ in range(rng.randrange(2, 13)):
            choices = ["Z"] + (["H"] if h_count < 7 else [])
            if nw >= 2:
                choices += ["CZ"]
            if nw >= 3:
                choices += ["CCZ"]
            kind = rng.choice(choices)
            arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}[kind]
            gates.append((kind, *rng.sample(range(nw), arity)))
            h_count += kind == "H"
        parity, input_bits = rng.randrange(1 << nw), rng.randrange(1 << nw)
        chart, meta = compile_circuit(nw, gates, parity, input_bits)
        final, ledger = simplify(chart, verify_small=True)
        assert chart.exact_sum() == final.exact_sum()
        assert abs(chart.exact_sum()) <= 1
        assert chart.exact_sum() == circuit_expectation_direct(nw, gates, parity, input_bits)
        normal = canonical_fourier(chart)
        assert normal["gamma"] == 1
        if len(chart.factors) <= 4:
            assert evaluate_fourier(normal) == chart.exact_sum()
            output["fourier_checks"] += 1
        output["random_circuits"] += 1
    for m in (3, 4, 5):
        triples = [(i, j, k) for i in range(m) for j in range(i + 1, m) for k in range(j + 1, m)]
        for a in (0, 1, (1 << m) - 1):
            gates = [("H", i) for i in range(m)] + [("CCZ", *v) for v in triples] + [("H", i) for i in range(m)]
            chart, meta = compile_circuit(m, gates, a)
            final, ledger = simplify(chart, verify_small=True)
            assert final.n == 0 and not final.factors
            f = frozenset(sum(1 << i for i in v) for v in triples)
            derivative = add(f, substitute(f, [Affine(1 << i, (a >> i) & 1) for i in range(m)]))
            target = Chart(m, derivative, (), Fraction(1, 2 ** m)).exact_sum()
            assert final.exact_sum() == target
            assert final.mass() <= 1
            output["one_layer_cases"].append({"qubits": m, "cubic_gates": len(triples),
                                              "parity": a, "value": str(target),
                                              "initial_mass": str(chart.mass()),
                                              "terminal_mass": str(final.mass()), "moves": len(ledger)})
    # A legitimate residual: the fixed rules do not promise that all charts solve.
    residual, ledger = simplify(Chart(3, frozenset(), ((x, y, z),), Fraction(1, 8)))
    assert residual.n == 3 and len(residual.factors) == 1 and not ledger
    output["unsolved_residual"] = {"n": 3, "factors": 1, "mass": str(residual.mass()),
                                    "meaning": "No available cleanup move; no hardness claim."}
    output["status"] = "all exact finite checks passed"
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.check:
        result = run_checks()
        text = json.dumps(result, indent=2)
        if args.output:
            args.output.write_text(text + "\n")
        print(text)
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
