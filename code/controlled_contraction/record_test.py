"""Linear records on balanced quadratic history fibers.

A recorded bit is the XOR of the hidden coordinates selected by an integer
mask, least significant bit first. The register starts clean, accumulates
the XOR coherently and is discarded. A normalized QuadraticFiberLaw and
a caller's guarantee of translation balance are required throughout.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from controlled_constraints import affine_images, independent_vectors, phase_value, polarization_rows
from controlled_cubic import Affine, add, bits, gf2_rank, substitute
from controlled_gaussian_kernels import GaussianChart, normalize_kernel
from controlled_layered import affine_solution
from controlled_output_law import QuadraticFiberLaw
from controlled_residual import restrict_coordinates

# This module exports an algorithm named test_record, not a pytest fixture.
__test__ = False


@dataclass(frozen=True)
class Witness:
    """An observable probability gap, recorded as an exact square.

    One address means read it directly. For a pair, CNOT from any
    differing bit to all other differing bits and apply H on that pivot.
    Either address in the transformed pair shows the stated absolute gap.
    The supplied linear twist changes relative sign on the original pair.
    """
    addresses: tuple[int, ...]
    gap_squared: Fraction
    twist: int | None = None


@dataclass(frozen=True)
class Result:
    terminal_tv: Fraction
    unchanged_state: bool
    allowed_basis: tuple[int, ...]  # Rows preserving terminal probabilities.
    witness: Witness | None


def _basis(law, rows, assume_balanced):
    if not assume_balanced or not law.normalized:
        raise ValueError("a normalized compiled law and translation balance are required")
    rows = tuple(rows)
    if any(not isinstance(a, int) or a < 0 or a.bit_length() > law.hidden_bits for a in rows):
        raise ValueError("row outside hidden space")
    return independent_vectors(rows)


def _fiber(law, z):
    d, b = law.hidden_bits, law.endpoint_bits
    if not isinstance(z, int) or z < 0 or z.bit_length() > b:
        raise ValueError("address outside endpoint space")
    return restrict_coordinates(law.phase, d+b, tuple(range(d, d+b)), z)


def matrix_entry(law: QuadraticFiberLaw, rows, z, z_prime, *, assume_balanced=False):
    """Exact real reduced matrix entry, including addresses of zero original mass."""
    basis = _basis(law, rows, assume_balanced)
    d, b = law.hidden_bits, law.endpoint_bits
    # Keep both constant terms. A relative sign may come from the endpoint alone.
    phase = add(_fiber(law, z), frozenset(m << d for m in _fiber(law, z_prime)))
    equal = tuple(Affine(a | (a << d)) for a in basis)
    chart = GaussianChart(2*d, 0, phase, equal, Fraction(1, 1 << (d+b)))
    kernel, _ = normalize_kernel(chart)
    return kernel.value(0)


def pair_loss(law: QuadraticFiberLaw, rows, z, z_prime, *, assume_balanced=False):
    """One bounded loss sample on two independent tickets of the original law.

    Mean = 1 - <psi|rho_L|psi>. No requirement that terminal laws agree.
    """
    recorded = matrix_entry(law, rows, z, z_prime, assume_balanced=assume_balanced)
    original = matrix_entry(law, (), z, z_prime, assume_balanced=assume_balanced)
    if not original:
        raise ValueError("pair loss requires two active original addresses")
    return 1 - recorded / original


def _weighted(law, piece, sign=frozenset(), prefix=()):
    """Sum p(z) (-1)^sign over a slice. Both filters use local coordinates."""
    acc = Fraction(0)
    for term in piece.terms:
        chart = GaussianChart(len(piece.columns), 0, add(term.phase, sign),
                              term.support + prefix, term.kappa)
        kernel, _ = normalize_kernel(chart)
        acc += kernel.value(0)
    return acc * (1 << (law.hidden_bits - piece.rank)) / (1 << law.endpoint_bits)


def _pick(law, piece, sign=frozenset(), target=0):
    """Descend through positive local prefix masses to an address of the given sign."""
    def mass(prefix):
        ordinary = _weighted(law, piece, prefix=prefix)
        signed = _weighted(law, piece, sign, prefix)
        return (ordinary + (-1)**target * signed) / 2

    prefix = ()
    total = mass(prefix)
    if total <= 0:
        raise ArithmeticError("requested sign has empty support")
    z = piece.offset
    for i, column in enumerate(piece.columns):
        zero = mass(prefix + (Affine(1 << i),))
        if not 0 <= zero <= total:
            raise ArithmeticError("invalid prefix partition")
        if zero:
            prefix += (Affine(1 << i),)
            total = zero
        else:
            prefix += (Affine(1 << i, 1),)
            z ^= column
    return z


def _translation(matrix, a):
    equations = tuple(Affine(v, (a >> i) & 1) for i, v in enumerate(matrix))
    return affine_solution(equations, len(matrix))[0]


def _sign(law, piece, shift):
    """Translate a twist to its sign polynomial in local endpoint coordinates."""
    d, b = law.hidden_bits, law.endpoint_bits
    cover = tuple(range(d))
    phase = add(restrict_coordinates(law.phase, d+b, cover, 0),
                restrict_coordinates(law.phase, d+b, cover, shift))
    return substitute(phase, list(affine_images(b, piece.columns, piece.offset)))


def _separate(law, basis, pieces, twist):
    selected = {}
    for piece, matrix, mass in pieces:
        sign = _sign(law, piece, _translation(matrix, twist))
        signed = _weighted(law, piece, sign)
        for target in (0, 1):
            if target not in selected and mass + (-1)**target * signed > 0:
                selected[target] = _pick(law, piece, sign, target)
        if len(selected) == 2:
            break
    z, other = selected[0], selected[1]
    before = matrix_entry(law, (), z, other, assume_balanced=True)
    after = matrix_entry(law, basis, z, other, assume_balanced=True)
    if not before or 2*abs(before-after) < abs(before):
        raise ArithmeticError("pair fails the quadratic sign bound")
    return Witness((z, other), (before-after)**2, twist)


def test_record(law: QuadraticFiberLaw, rows, *, assume_balanced=False) -> Result:
    """Return terminal TV, state equality, terminally safe row space and witness.

    The original slice and expansion costs are charged. No extra enumeration
    over endpoints, twists or hidden strings occurs. Balance is a precondition
    beyond the compiler's mass check. This function does not prove it.
    """
    d = law.hidden_bits
    basis = _basis(law, rows, assume_balanced)
    overlap = Fraction(0)
    combined = []
    pieces = []
    changed = None
    for piece in law.slices:
        matrix = polarization_rows(_fiber(law, piece.offset), d)
        radical = affine_solution(tuple(Affine(v) for v in matrix), d)[1]
        combined.extend(radical)
        projected = [sum(((v & a).bit_count() % 2) << i for i, a in enumerate(basis))
                     for v in radical]
        rank = gf2_rank(projected)
        mass = _weighted(law, piece)
        overlap += mass / (1 << rank)
        pieces.append((piece, matrix, mass))
        if rank and changed is None:
            changed = piece, rank
    allowed = affine_solution(tuple(Affine(v) for v in combined), d)[1]
    if changed is not None:
        piece, rank = changed
        z = _pick(law, piece)
        gap = Fraction(1 << (d-piece.rank), 1 << law.endpoint_bits) * (1-Fraction(1, 1 << rank))
        return Result(1-overlap, False, allowed, Witness((z,), gap**2))

    # A sum of two rows diagnoses a changing polar coefficient only after
    # checking that all the linear coefficients are globally constant.
    linear = [Fraction(0) for _ in basis]
    pairs = {}
    varying_pair = None
    for piece, matrix, _ in pieces:
        shifts = [_translation(matrix, a) for a in basis]
        for i, shift in enumerate(shifts):
            linear[i] += _weighted(law, piece, _sign(law, piece, shift))
        for i, j in combinations(range(len(basis)), 2):
            c = (shifts[i] & basis[j]).bit_count() % 2
            if pairs.setdefault((i, j), c) != c:
                varying_pair = basis[i] ^ basis[j]
    twist = next((a for a, value in zip(basis, linear) if abs(value) != 1), varying_pair)
    if twist is None:
        return Result(Fraction(0), True, allowed, None)
    return Result(Fraction(0), False, allowed, _separate(law, basis, pieces, twist))


def _restrict_basis(basis, masks):
    """Intersect span(basis) with the common null space of the masks."""
    constraints = tuple(Affine(sum(((v & a).bit_count() % 2) << i
                                   for i, a in enumerate(basis))) for v in masks)
    free = affine_solution(constraints, len(basis))[1]
    result = []
    for coeffs in free:
        row = 0
        for i in bits(coeffs):
            row ^= basis[i]
        result.append(row)
    return tuple(result)


def invisible_basis(law: QuadraticFiberLaw, menu=None, *, assume_balanced=False):
    """Find all invisible rows when the active slices have one polarization.

    A menu supplies generators of the candidate row space. The returned
    basis is jointly invisible and spans every individually invisible
    candidate. Reject the varying-polarization case, where closure can fail.
    """
    d = law.hidden_bits
    if menu is None:
        menu = (1 << i for i in range(d))
    basis = _basis(law, menu, assume_balanced)
    matrices = {polarization_rows(_fiber(law, p.offset), d) for p in law.slices}
    if len(matrices) != 1:
        raise ValueError("requires one polarization on the active slices")
    matrix = matrices.pop()
    radical = affine_solution(tuple(Affine(v) for v in matrix), d)[1]
    basis = _restrict_basis(basis, radical)
    while basis:
        result = test_record(law, basis, assume_balanced=True)
        if result.unchanged_state:
            break
        z, other = result.witness.addresses
        # The polarizations cancel. The difference, with its constant
        # removed, is linear in the shift and hence in the candidate row.
        difference = add(_fiber(law, z), _fiber(law, other))
        mask = sum((phase_value(difference, _translation(matrix, a)) ^ int(0 in difference)) << i
                   for i, a in enumerate(basis))
        if not mask:
            raise ArithmeticError("witness did not impose a constraint")
        pivot = mask.bit_length() - 1
        basis = tuple(a ^ (basis[pivot] if mask >> i & 1 else 0)
                      for i, a in enumerate(basis) if i != pivot)
    return basis
