#!/usr/bin/env python3
"""Exact open quadratic-constraint conversion and rank-two-core recognition.

The boundary is never enumerated or relabeled.  A supplied global linear slice
gives at most 2**(h+rho) real Gaussian terms.  A complete fixed-parameter search
finds rank-two polarization cores of codimension at most c.  Search and output
caps are checked before their exponential candidate lists are expanded.

Arithmetic is rational.  This is a bounded reference implementation, not a
universal representation finder.  See the accompanying derivation note.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from controlled_cubic import Affine, Poly, add, bits, gf2_rank, inverse, substitute
from controlled_constraints import (
    QuadraticConstraintChart, find_rank_two_slice, phase_value,
    polarization_rows, validate_phase,
)
from controlled_layered import affine_solution
from controlled_gaussian_kernels import BoundaryKernel, GaussianChart, normalize_kernel
from controlled_residual import restrict_coordinates, slicing_basis


class WorkCapExceeded(ValueError):
    """No approximate answer is implied when an exact-work cap is exceeded."""


def _basis(vectors):
    pivots = {}
    for original in vectors:
        row = original
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    for p in sorted(pivots):
        for q in sorted(pivots):
            if q > p and (pivots[q] >> p) & 1:
                pivots[q] ^= pivots[p]
    return tuple(pivots[p] for p in sorted(pivots))


def _span(vectors):
    out = [0]
    for vector in vectors:
        out += [x ^ vector for x in out]
    return out


def _intersection(left, right):
    """Intersection basis by dependencies among two explicit spanning lists."""
    left, right = _basis(left), _basis(right)
    pivots, answers = {}, []
    for i, original in enumerate(left + right):
        row, witness = original, 1 << i
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row, witness
                break
            previous, combination = pivots[p]
            row ^= previous
            witness ^= combination
        if not row:
            vector = 0
            for j in bits(witness & ((1 << len(left)) - 1)):
                vector ^= left[j]
            if vector:
                answers.append(vector)
    return _basis(answers)


def _pairs(n):
    return tuple(combinations(range(n), 2))


def _encode(poly, n):
    return sum(1 << k for k, (i, j) in enumerate(_pairs(n))
               if ((1 << i) | (1 << j)) in poly)


def _decode(vector, n):
    return frozenset((1 << i) | (1 << j) for k, (i, j) in enumerate(_pairs(n))
                     if (vector >> k) & 1)


def _wedge(a, b, n):
    return sum(1 << k for k, (i, j) in enumerate(_pairs(n))
               if (((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1)


def _plane(vector, n):
    rows = _basis(polarization_rows(_decode(vector, n), n))
    return rows if len(rows) == 2 else None


@dataclass(frozen=True)
class CoreResult:
    found: bool
    ambient_bits: int
    span_dimension: int
    allowed_defect: int
    core_basis: tuple[Poly, ...]
    actual_defect: int | None
    kind: str
    searched_forms: int
    tested_candidates: int


def find_rank_two_core(polars: tuple[Poly, ...], n: int, c: int, *,
                       max_search_work: int = 1_000_000) -> CoreResult:
    """Complete search for a codimension <=c all-rank-at-most-two subspace.

    The parameter is the codimension inside the supplied polarization span.
    c>=r returns the zero core.  An over-cap call raises before enumeration.
    A negative result excludes this parameter condition, not tractability.
    """
    if not isinstance(c, int) or c < 0 or not isinstance(max_search_work, int) or max_search_work < 0:
        raise ValueError("nonnegative integer defect and search cap required")
    validate_phase(frozenset(), n)
    for p in polars:
        validate_phase(p, n)
    space = _basis(_encode(p, n) for p in polars)
    r, required = len(space), len(space) - c
    if required <= 0:
        return CoreResult(True, n, r, c, (), r, "zero", 0, 0)
    large = r > c + 3
    dimension = c + 1 if large else r
    count = (1 << dimension) - 1
    bound = count + 3 * count + (0 if large else count * (count - 1) // 2)
    if bound > max_search_work:
        raise WorkCapExceeded("rank-two-core candidate search exceeds its cap")
    forms = _span(space[:dimension])[1:]
    planes = [p for v in forms if (p := _plane(v, n)) is not None]
    tested = 0
    seen_stars = set()
    for a, b in planes:
        for u in (a, b, a ^ b):
            if u in seen_stars:
                continue
            seen_stars.add(u)
            tested += 1
            core = _intersection(space, (_wedge(u, 1 << i, n) for i in range(n)))
            if len(core) >= required:
                return CoreResult(True, n, r, c, tuple(_decode(v, n) for v in core),
                                  r - len(core), "star", count, tested)
    if not large:
        seen_tops = set()
        for first, second in combinations(planes, 2):
            support = _basis(first + second)
            if len(support) != 3 or support in seen_tops:
                continue
            seen_tops.add(support)
            tested += 1
            core = _intersection(space, (_wedge(a, b, n) for a, b in combinations(support, 2)))
            if len(core) >= required:
                return CoreResult(True, n, r, c, tuple(_decode(v, n) for v in core),
                                  r - len(core), "top", count, tested)
    return CoreResult(False, n, r, c, (), None, "not_found", count, tested)


@dataclass(frozen=True)
class OpenConstraintChart:
    internal_bits: int
    boundary_bits: int
    phase: Poly
    constraints: tuple[Poly, ...]
    kappa: Fraction = Fraction(1)

    def validate(self):
        if any(not isinstance(s, int) or s < 0 for s in (self.internal_bits, self.boundary_bits)):
            raise ValueError("nonnegative dimensions required")
        n = self.internal_bits + self.boundary_bits
        validate_phase(self.phase, n)
        for q in self.constraints:
            validate_phase(q, n)
        if not isinstance(self.kappa, (int, Fraction)):
            raise ValueError("an exact rational scalar is required")


@dataclass(frozen=True)
class OpenConversion:
    boundary_bits: int
    terms: tuple[BoundaryKernel, ...]
    slice_rows: tuple[int, ...]
    restricted_polarization_dimension: int
    planned_branches: int
    actual_branches: int
    internal_assignments_enumerated: int = 0
    boundary_assignments_enumerated: int = 0

    def value(self, boundary: int) -> Fraction:
        if not isinstance(boundary, int) or boundary < 0 or boundary.bit_length() > self.boundary_bits:
            raise ValueError("boundary value is outside the declared register")
        return sum((term.value(boundary) for term in self.terms), Fraction(0))


def _slice_data(chart, rows):
    n, h = chart.internal_bits + chart.boundary_bits, len(rows)
    images = slicing_basis(rows, n)
    forward = inverse([image.mask for image in images])
    selected = (1 << h) - 1
    pivots, affine = {}, []
    for original in chart.constraints:
        q, translated = original, substitute(original, list(images))
        while True:
            top = frozenset(m for m in translated if m.bit_count() == 2 and not m & selected)
            if not top:
                affine.append(translated)
                break
            pivot = max(top)
            if pivot not in pivots:
                pivots[pivot] = q, translated
                break
            old, moved = pivots[pivot]
            q, translated = add(q, old), add(translated, moved)
    return forward, tuple(affine), tuple(pivots.values())


def convert_open(chart: OpenConstraintChart, *, slice_rows=(),
                 max_branches: int = 4096) -> OpenConversion:
    """Exact pointwise conversion using a supplied full-live-space slice.

    No closed preprocessor is applied: it could eliminate or relabel retained
    boundary coordinates.  All affine support and normalization stay explicit.
    """
    chart.validate()
    if not isinstance(max_branches, int) or max_branches < 0:
        raise ValueError("nonnegative branch cap required")
    rows = tuple(slice_rows)
    n, h = chart.internal_bits + chart.boundary_bits, len(rows)
    forward, affine, exceptional = _slice_data(chart, rows)
    rho = len(exceptional)
    planned = 1 << (h + rho)
    if not chart.kappa:
        return OpenConversion(chart.boundary_bits, (), rows, rho, planned, 0)
    if planned > max_branches:
        raise WorkCapExceeded("open conversion exceeds its branch cap")
    output = []
    for fiber in range(1 << h):
        equations = [Affine(row, (fiber >> i) & 1) for i, row in enumerate(rows)]
        for translated in affine:
            restricted = restrict_coordinates(translated, n, tuple(range(h)), fiber)
            if any(m.bit_count() > 1 for m in restricted):
                raise ArithmeticError("a sliced core test failed to become affine")
            mask = 0
            for m in restricted:
                if m:
                    mask ^= forward[h + m.bit_length() - 1]
            equations.append(Affine(mask, int(0 in restricted)))
        for character in range(1 << rho):
            phase = add(chart.phase, *(exceptional[i][0] for i in bits(character)))
            branch = GaussianChart(chart.internal_bits, chart.boundary_bits, phase,
                                   tuple(equations), Fraction(chart.kappa) / (1 << rho))
            kernel, _ = normalize_kernel(branch)
            if kernel.kappa:
                output.append(kernel)
    return OpenConversion(chart.boundary_bits, tuple(output), rows, rho, planned, planned)


def convert_near_rank_two(chart: OpenConstraintChart, c: int, *, slice_rows=(),
                          max_search_work=1_000_000, max_branches=4096):
    """Find a rank-two core after a supplied slice, then convert the open chart.

    Returns (CoreResult, OpenConversion or None).  A failed core search is an
    exact negative answer to that structural test, not a numerical estimate.
    """
    chart.validate()
    rows = tuple(slice_rows)
    n, h = chart.internal_bits + chart.boundary_bits, len(rows)
    images = slicing_basis(rows, n)
    forward = inverse([image.mask for image in images])
    selected = (1 << h) - 1
    restricted = tuple(frozenset(m >> h for m in substitute(q, list(images))
                                if m.bit_count() == 2 and not m & selected)
                       for q in chart.constraints)
    core = find_rank_two_core(restricted, n - h, c, max_search_work=max_search_work)
    if not core.found:
        return core, None
    local = find_rank_two_slice(QuadraticConstraintChart(n - h, frozenset(), core.core_basis))
    if local is None:
        raise ArithmeticError("core discovery returned a non-rank-two space")
    extra = []
    for row in local[0]:
        lifted = 0
        for i in bits(row):
            lifted ^= forward[h + i]
        extra.append(lifted)
    result = convert_open(chart, slice_rows=rows + tuple(extra), max_branches=max_branches)
    if result.restricted_polarization_dimension > core.actual_defect:
        raise ArithmeticError("killing the core left too many polarization directions")
    return core, result


def gaussian_overlap(left: BoundaryKernel, right: BoundaryKernel,
                     equations: tuple[Affine, ...] = (), parity: int = 0) -> Fraction:
    """Exact real overlap, optionally with affine conditioning and Z parity."""
    left.validate()
    right.validate()
    if left.boundary_bits != right.boundary_bits:
        raise ValueError("overlap boundary dimensions differ")
    n = left.boundary_bits
    if parity < 0 or parity.bit_length() > n:
        raise ValueError("parity outside boundary")
    phase = add(left.phase, right.phase, frozenset(1 << i for i in bits(parity)))
    chart = GaussianChart(n, 0, phase, left.support + right.support + tuple(equations),
                          left.kappa * right.kappa)
    kernel, _ = normalize_kernel(chart)
    return kernel.value(0)


def _solve_consistent(matrix, rhs):
    n = len(rhs)
    rows = [[Fraction(v) for v in row] + [Fraction(rhs[i])] for i, row in enumerate(matrix)]
    pivots, row_index = [], 0
    for col in range(n):
        found = next((i for i in range(row_index, n) if rows[i][col]), None)
        if found is None:
            continue
        rows[row_index], rows[found] = rows[found], rows[row_index]
        pivot = rows[row_index][col]
        rows[row_index] = [x / pivot for x in rows[row_index]]
        for i in range(n):
            if i != row_index and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[row_index])]
        pivots.append(col)
        row_index += 1
    if any(not any(row[:n]) and row[n] for row in rows):
        raise ArithmeticError("Gram normal equations were inconsistent")
    answer = [Fraction(0)] * n
    for i, col in enumerate(pivots):
        answer[col] = rows[i][-1]
    return tuple(answer)


def recode_gaussian_sum(source: tuple[BoundaryKernel, ...],
                        destination: tuple[BoundaryKernel, ...], *, boundary_bits: int):
    """Project an actual coherent sum into a supplied Gaussian span.

    Scalars of source and destination atoms are part of their functions.
    A singular or redundant destination catalogue is supported.  Empty spans
    are supported; all norms use unnormalized counting measure on the boundary.
    """
    if any(k.boundary_bits != boundary_bits for k in source + destination):
        raise ValueError("catalogues must share the declared boundary")
    norm_squared = sum((gaussian_overlap(a, b) for a in source for b in source), Fraction(0))
    gram = tuple(tuple(gaussian_overlap(a, b) for b in destination) for a in destination)
    overlaps = tuple(sum((gaussian_overlap(a, b) for b in source), Fraction(0)) for a in destination)
    coefficients = _solve_consistent(gram, overlaps)
    residual_squared = norm_squared - sum((h * b for h, b in zip(overlaps, coefficients)), Fraction(0))
    if residual_squared < 0:
        raise ArithmeticError("negative exact squared residual")
    return {"coefficients": coefficients, "residual_squared": residual_squared,
            "source_norm_squared": norm_squared, "gram": gram, "cross_overlaps": overlaps}


def gaussian_sum_mass(terms: tuple[BoundaryKernel, ...], *, equations=()) -> Fraction:
    """Exact affine-event probability mass of the unnormalized amplitude sum."""
    return sum((gaussian_overlap(a, b, tuple(equations)) for a in terms for b in terms), Fraction(0))


def _affine_hull_equations(point, columns, n):
    solution = affine_solution(tuple(Affine(column) for column in columns), n)
    if solution is None:
        raise ArithmeticError("homogeneous annihilator was inconsistent")
    return tuple(Affine(row, (row & point).bit_count() & 1) for row in solution[1])


def recognize_gaussian_sum(terms: tuple[BoundaryKernel, ...], *, boundary_bits: int):
    """Complete exact recognition of ONE Gaussian function, without a catalogue.

    Affine-event squared masses discover the affine hull of the actual nonzero
    support.  Point values interpolate the unique possible quadratic sign on
    that hull.  One exact Gram residual proves or rejects global equality.
    This is polynomial in the supplied Gaussian-list size and bit complexity;
    it does not search for an optimal sum of two or more new Gaussian atoms.
    """
    n = boundary_bits
    if not isinstance(n, int) or n < 0 or any(t.boundary_bits != n for t in terms):
        raise ValueError("invalid common boundary")
    for term in terms:
        term.validate()
    queries = 0

    def mass(equations=()):
        nonlocal queries
        queries += 1
        return gaussian_sum_mass(terms, equations=equations)

    total = mass()
    if total == 0:
        return {"is_gaussian": True, "kernel": BoundaryKernel(n, kappa=Fraction(0)),
                "mass_queries": queries, "support_dimension": -1, "residual_squared": Fraction(0)}
    if total < 0:
        raise ArithmeticError("negative exact squared norm")

    def support_point(outside=None):
        prefix, point = [], 0
        for i in range(n):
            zero = tuple(prefix) + (Affine(1 << i),)
            remaining = mass(zero)
            if outside is not None:
                remaining -= mass(zero + outside)
            if remaining > 0:
                prefix.append(Affine(1 << i))
            else:
                prefix.append(Affine(1 << i, 1))
                point |= 1 << i
        return point

    origin = support_point()
    columns = []
    support = _affine_hull_equations(origin, columns, n)
    while mass(support) != total:
        point = support_point(support)
        difference = point ^ origin
        if gf2_rank(columns + [difference]) != len(columns) + 1:
            raise ArithmeticError("support search did not enlarge its affine hull")
        columns.append(difference)
        support = _affine_hull_equations(origin, columns, n)

    def amplitude(point):
        return sum((term.value(point) for term in terms), Fraction(0))

    scalar = amplitude(origin)
    if not scalar:
        raise ArithmeticError("nonzero-support search found a zero amplitude")
    r, linear, phase = len(columns), [], set()

    def sign(point):
        value = amplitude(point)
        if value == scalar:
            return 0
        if value == -scalar:
            return 1
        return None

    for i, column in enumerate(columns):
        coefficient = sign(origin ^ column)
        if coefficient is None:
            return {"is_gaussian": False, "kernel": None, "mass_queries": queries,
                    "support_dimension": r, "reason": "nonconstant_magnitude"}
        linear.append(coefficient)
        if coefficient:
            phase.add(1 << i)
    for i, j in combinations(range(r), 2):
        coefficient = sign(origin ^ columns[i] ^ columns[j])
        if coefficient is None:
            return {"is_gaussian": False, "kernel": None, "mass_queries": queries,
                    "support_dimension": r, "reason": "missing_or_wrong_pair_value"}
        if coefficient ^ linear[i] ^ linear[j]:
            phase.add((1 << i) | (1 << j))
    coordinates = []
    for j in range(r):
        solution = affine_solution(tuple(Affine(column, int(i == j))
                                         for i, column in enumerate(columns)), n)
        if solution is None:
            raise ArithmeticError("independent support columns lacked a left inverse")
        row = solution[0]
        coordinates.append(Affine(row, (row & origin).bit_count() & 1))
    ambient_phase = substitute(frozenset(phase), coordinates)
    candidate = BoundaryKernel(n, ambient_phase, support, scalar)
    residual = total + gaussian_overlap(candidate, candidate) - 2 * sum(
        (gaussian_overlap(term, candidate) for term in terms), Fraction(0))
    if residual < 0:
        raise ArithmeticError("negative exact recognition residual")
    return {"is_gaussian": residual == 0, "kernel": candidate if not residual else None,
            "mass_queries": queries, "support_dimension": r, "residual_squared": residual,
            "reason": "verified" if not residual else "nonquadratic_global_residual"}


def _real_clifford_update(atom, gate):
    n, name = atom.boundary_bits, gate[0]
    if name == "H":
        wire = gate[1]
        images = [Affine(1 if i == wire else 1 << (i + 1)) for i in range(n)]
        phase = add(substitute(atom.phase, images), frozenset({1 | (1 << (wire + 1))}))
        chart = GaussianChart(1, n, phase, tuple(eq.compose(images) for eq in atom.support), atom.kappa)
        return normalize_kernel(chart)[0]
    if name in ("Z", "CZ"):
        monomial = sum(1 << i for i in gate[1:])
        return BoundaryKernel(n, add(atom.phase, frozenset({monomial})), atom.support, atom.kappa)
    images = [Affine(1 << i) for i in range(n)]
    if name == "X":
        i = gate[1]
        images[i] = Affine(1 << i, 1)
    elif name == "CNOT":
        control, target = gate[1:]
        images[target] = Affine((1 << target) | (1 << control))
    elif name == "SWAP":
        i, j = gate[1:]
        images[i], images[j] = images[j], images[i]
    else:
        raise ValueError("unsupported real Clifford gate")
    return BoundaryKernel(n, substitute(atom.phase, images),
                          tuple(eq.compose(images) for eq in atom.support), atom.kappa)


def simulate_gaussian_returns(n: int, gates, *, max_ccz_gap: int,
                              input_bits: int = 0, parity: int = 1):
    """Detect every exact Gaussian return under a bounded non-Clifford gap.

    Keep amplitudes unnormalized by a shared factor 2**(-H/2), where H is the
    Hadamard count.  Thus all stored arithmetic remains rational.  No supplied
    checkpoint schedule is used.  The last tail need not end in a Gaussian.
    """
    if (not isinstance(n, int) or n < 0 or not isinstance(max_ccz_gap, int) or max_ccz_gap < 0
            or input_bits < 0 or input_bits.bit_length() > n
            or parity < 0 or parity.bit_length() > n):
        raise ValueError("invalid circuit dimensions or gap cap")
    arities = {"H": 1, "X": 1, "Z": 1, "CZ": 2, "CNOT": 2, "SWAP": 2, "CCZ": 3}
    gates = tuple(tuple(gate) for gate in gates)
    for gate in gates:
        if (not gate or gate[0] not in arities or len(gate) != arities[gate[0]] + 1
                or len(set(gate[1:])) != len(gate) - 1
                or any(not isinstance(i, int) or i < 0 or i >= n for i in gate[1:])):
            raise ValueError("invalid literal gate")
    terms = (BoundaryKernel(n, support=tuple(Affine(1 << i, (input_bits >> i) & 1) for i in range(n))),)
    hadamards = gap = total_queries = largest_gap = 0
    max_atoms = 1
    returns = []
    for index, gate in enumerate(gates):
        if gate[0] == "CCZ":
            if gap == max_ccz_gap:
                return {"status": "unresolved", "next_gate": index, "terms": terms,
                        "hadamards": hadamards, "returns": tuple(returns), "max_atoms": max_atoms,
                        "reason": "non_clifford_gap_cap", "mass_queries": total_queries,
                        "gap_cap": max_ccz_gap, "certified_gap_lower_bound": gap + 1}
            updated = list(terms)
            for atom in terms:
                projected, _ = normalize_kernel(GaussianChart(0, n, atom.phase,
                    atom.support + tuple(Affine(1 << i, 1) for i in gate[1:]), -2 * atom.kappa))
                if projected.kappa:
                    updated.append(projected)
            terms = tuple(updated)
            gap += 1
            largest_gap = max(largest_gap, gap)
            max_atoms = max(max_atoms, len(terms))
            result = recognize_gaussian_sum(terms, boundary_bits=n)
            total_queries += result["mass_queries"]
            if result["is_gaussian"]:
                terms = (result["kernel"],)
                returns.append(index)
                gap = 0
        else:
            terms = tuple(out for atom in terms if (out := _real_clifford_update(atom, gate)).kappa)
            hadamards += gate[0] == "H"
            max_atoms = max(max_atoms, len(terms))
    norm = gaussian_sum_mass(terms)
    if norm != 1 << hadamards:
        raise ArithmeticError("literal circuit normalization failed")
    numerator = sum((gaussian_overlap(a, b, parity=parity) for a in terms for b in terms), Fraction(0))
    return {"status": "exact", "value": numerator / norm, "terms": terms,
            "hadamards": hadamards, "returns": tuple(returns), "max_atoms": max_atoms,
            "mass_queries": total_queries, "norm_squared": norm, "actual_return_gap": largest_gap}


def sample_dyadic_gaussian_sum(terms: tuple[BoundaryKernel, ...], *, boundary_bits: int,
                              denominator_bits: int, ticket: int) -> int:
    """Map one uniform denominator_bits-bit ticket to the exact output law.

    Caller supplies the common dyadic probability-denominator promise.  It is
    valid for a verified exact H/affine/Z/CZ/CCZ state with denominator_bits the
    number of H gates.  This rational module supports its rational-amplitude
    subclass.  All queried prefix masses are checked for integrality.
    """
    if (not isinstance(denominator_bits, int) or denominator_bits < 0
            or not isinstance(boundary_bits, int) or boundary_bits < 0
            or not isinstance(ticket, int) or ticket < 0 or ticket >= (1 << denominator_bits)):
        raise ValueError("invalid dimension, denominator, or ticket")
    if any(t.boundary_bits != boundary_bits for t in terms):
        raise ValueError("sampling boundaries differ")
    total_mass = gaussian_sum_mass(terms)
    if total_mass <= 0:
        raise ValueError("sampling requires positive total squared mass")
    scale, prefix, outcome = 1 << denominator_bits, [], 0
    remaining = scale
    for i in range(boundary_bits):
        zero_mass = scale * gaussian_sum_mass(terms, equations=tuple(prefix) + (Affine(1 << i),)) / total_mass
        if zero_mass.denominator != 1 or not 0 <= zero_mass <= remaining:
            raise ValueError("dyadic-prefix denominator promise failed")
        zero_count = zero_mass.numerator
        if ticket < zero_count:
            prefix.append(Affine(1 << i))
            remaining = zero_count
        else:
            ticket -= zero_count
            remaining -= zero_count
            prefix.append(Affine(1 << i, 1))
            outcome |= 1 << i
        if not 0 <= ticket < remaining:
            raise ArithmeticError("ticket left the chosen mass interval")
    return outcome
