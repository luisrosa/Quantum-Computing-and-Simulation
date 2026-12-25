#!/usr/bin/env python3
"""Exact M1 verification against independent finite truth tables and propagation.

The affine verifier itself never enumerates histories. This suite deliberately
uses independent small enumeration to test signs, normalization and dimension
transport. Gold checks verify finite-field ingredients, not every affine map.
Run from the PvBQP root or from any working directory; no legacy note import.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import random
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "affine_cancellation"))
from cancellation import (
    AffineSpace, BooleanPolynomial, History, AffineCertificate,
    WorkLimitExceeded, apply_affine_cancellation, apply_sequence,
    common_cubic_radical, quadratic_gauss_sum, extract_real_history,
    evaluate_terminal_parity, find_rank_one_certificate,
    endpoint_mass_numerator, sample_terminal_endpoint,
    find_separated_rank_three_certificate, rank_three_block_family,
    reduce_separated_blocks,
)

def bit_dot(x: int, y: int) -> int:
    return (x & y).bit_count() & 1


def anf_eval(monomials: set[int], x: int) -> int:
    value = 0
    for monomial in monomials:
        value ^= (x & monomial) == monomial
    return int(value)


def truth_anf(values: list[int]) -> set[int]:
    """Möbius transform of a Boolean truth table, independent of the module."""
    coeff = list(values)
    n = (len(coeff) - 1).bit_length()
    assert len(coeff) == 1 << n
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    return {mask for mask, value in enumerate(coeff) if value}


def degree_of_table(values: list[int]) -> int:
    return max((mask.bit_count() for mask in truth_anf(values)), default=-1)


def signed_sum(values: list[int]) -> int:
    return sum(1 - 2 * value for value in values)


def linear_span(basis: list[int]) -> list[int]:
    values = [0]
    for vector in basis:
        values += [x ^ vector for x in values]
    assert len(set(values)) == len(values), "Expected an independent basis"
    return values


def autocorrelation(values: list[int], shift: int) -> int:
    return sum(1 - 2 * (value ^ values[x ^ shift])
               for x, value in enumerate(values))


def third_difference(values: list[int], h: int, v: int, w: int) -> int:
    return (values[0] ^ values[h] ^ values[v] ^ values[w]
            ^ values[h ^ v] ^ values[h ^ w] ^ values[v ^ w]
            ^ values[h ^ v ^ w])


def cubic_core(a: int, b: int) -> int:
    """Six-variable cubic with a rank-three affine cancellation symmetry."""
    a0, a1, a2 = ((a >> i) & 1 for i in range(3))
    q = ((a0 ^ a1 ^ a2 ^ (a1 & a2))
         | ((a1 ^ a2 ^ (a0 & a2)) << 1)
         | ((a2 ^ (a0 & a1)) << 2))
    return bit_dot(b, q)


def field_multiply(a: int, b: int, dimension: int, modulus: int) -> int:
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & (1 << dimension):
            a ^= modulus
        b >>= 1
    return result


def field_trace(a: int, dimension: int, modulus: int) -> int:
    result = 0
    for _ in range(dimension):
        result ^= a
        a = field_multiply(a, a, dimension, modulus)
    assert result in (0, 1)
    return result


def field_power(a: int, exponent: int, dimension: int, modulus: int) -> int:
    result = 1
    while exponent:
        if exponent & 1:
            result = field_multiply(result, a, dimension, modulus)
        a = field_multiply(a, a, dimension, modulus)
        exponent >>= 1
    return result


def all_binary_subspaces(n: int, dimension: int) -> set[frozenset[int]]:
    spaces = {frozenset({0})}
    for _ in range(dimension):
        spaces = {space | frozenset(x ^ vector for x in space)
                  for space in spaces for vector in range(1 << n)
                  if vector not in space}
    return spaces


def span_as_set(vectors: set[int]) -> set[int]:
    result = {0}
    for vector in vectors:
        if vector not in result:
            result |= {x ^ vector for x in tuple(result)}
    return result


class AlgebraicIdentityChecks(unittest.TestCase):
    def test_affine_rank_three_core(self) -> None:
        values = [cubic_core(x & 7, x >> 3) for x in range(64)]
        self.assertEqual(degree_of_table(values), 3)
        self.assertEqual([sum(cubic_core(a, 1 << i) << i for i in range(3))
                          for a in range(8)], [0, 1, 3, 6, 7, 4, 5, 2])
        for x in range(64):
            a, b = x & 7, x >> 3
            tau = (a ^ b) | (b << 3)
            tau_tau = ((tau & 7) ^ (tau >> 3)) | (tau & ~7)
            self.assertEqual(tau_tau, x)
            self.assertEqual(values[x] ^ values[tau], int(b != 0))
        for h in range(8):
            self.assertEqual(autocorrelation(values, h), 64 if h == 0 else 0)
        radical = [h for h in range(64)
                   if all(third_difference(values, h, 1 << i, 1 << j) == 0
                          for i in range(6) for j in range(i + 1, 6))]
        self.assertEqual(radical, [0])
        amplitudes = [sum(1 - 2 * cubic_core(a, b) for a in range(8))
                      for b in range(8)]
        self.assertEqual(amplitudes, [8, 0, 0, 0, 0, 0, 0, 0])


    def test_balanced_affine_quotient_preserves_every_endpoint(self) -> None:
        # Tensor the six-variable core with a cubic phase on three spectator
        # variables.  The affine quotient removes six coordinates and leaves
        # the spectator phase exactly, including its signs and normalization.
        n = 9
        values = [cubic_core(x & 7, (x >> 3) & 7)
                  ^ int((x >> 6) == 7) for x in range(1 << n)]
        for h in range(8):
            self.assertEqual(autocorrelation(values, h),
                             1 << n if h == 0 else 0)
        for endpoint in range(64):
            b, c = endpoint & 7, endpoint >> 3
            old_sum = sum(1 - 2 * values[a | (b << 3) | (c << 6)]
                          for a in range(8))
            quotient_sum = (1 - 2 * int(c == 7)) if b == 0 else 0
            # t-t'=6 and therefore the unnormalized sum changes by 2^3.
            self.assertEqual(old_sum, 8 * quotient_sum)
            self.assertEqual(Fraction(old_sum * old_sum, 1 << n),
                             Fraction(quotient_sum * quotient_sum, 8))


    def test_balance_is_needed_for_fixed_coset_coherence(self) -> None:
        # f(a,b)=a, tau(a,b)=(a+b,b): valid sign reversal, but on b=0
        # its fixed signs differ within the a-orbit.  This pair is unbalanced.
        values = [x & 1 for x in range(4)]
        for x in range(4):
            tau = x ^ ((x >> 1) & 1)
            self.assertEqual(values[x] ^ values[tau], (x >> 1) & 1)
        self.assertEqual(autocorrelation(values, 1), -4)
        self.assertNotEqual(values[0], values[1])


    def test_affine_offsets(self) -> None:
        for epsilon in range(8):
            values = [cubic_core(x & 7, (x >> 3) ^ epsilon)
                      for x in range(64)]
            for x in range(64):
                a, b = x & 7, x >> 3
                tau = (a ^ b ^ epsilon) | (b << 3)
                self.assertEqual(values[x] ^ values[tau], int(b != epsilon))
            for b in range(8):
                orbit_average = Fraction(sum(1 - 2 * values[a | (b << 3)]
                                             for a in range(8)), 8)
                self.assertEqual(orbit_average, int(b == epsilon))


    def test_affine_degree_bound_sharp_family(self) -> None:
        for rank in range(1, 6):
            n = 2 * rank
            values = []
            derivative = []
            for x in range(1 << n):
                a, b = x & ((1 << rank) - 1), x >> rank
                f = sum(((a >> i) & 1)
                        * int((b & ((1 << i) - 1)) == 0)
                        for i in range(rank)) & 1
                a_tau = a ^ b
                f_tau = sum(((a_tau >> i) & 1)
                            * int((b & ((1 << i) - 1)) == 0)
                            for i in range(rank)) & 1
                values.append(f)
                derivative.append(f ^ f_tau)
                self.assertEqual(f ^ f_tau, int(b != 0))
            self.assertEqual(degree_of_table(values), rank)
            self.assertEqual(degree_of_table(derivative), rank)


    def test_reversible_circuit_positive_survivors(self) -> None:
        # H on three inputs followed by two reversible Toffoli gates:
        # s0 <- x0*x1, s1 <- s0*x2, each on a fresh zero ancilla.
        # Each Toffoli is H CCZ H.  a0,a1 are the intermediate H seeds;
        # they never appear in the final endpoint.
        n, gate_count, t = 3, 2, 7
        counts: Counter[int] = Counter()
        survivor_counts: Counter[int] = Counter()
        values = []
        for u in range(1 << t):
            x, s, a = u & 7, (u >> 3) & 3, u >> 5
            x0, x1, x2 = ((x >> i) & 1 for i in range(3))
            s0, s1 = s & 1, (s >> 1) & 1
            q = [s0 ^ (x0 & x1), s1 ^ (s0 & x2)]
            phase = bit_dot(a, q[0] | (q[1] << 1))
            values.append(phase)
            endpoint = x | (s << 3)
            counts[endpoint] += 1 - 2 * phase
            if not any(q):
                survivor_counts[endpoint] += 1
                self.assertEqual(phase, 0)
            else:
                first = next(j for j, value in enumerate(q) if value)
                tau = u ^ (1 << (5 + first))
                a_tau = tau >> 5
                self.assertEqual((tau & 31), endpoint)
                self.assertEqual(bit_dot(a_tau, q[0] | (q[1] << 1)),
                                 phase ^ 1)
                self.assertEqual(tau ^ (1 << (5 + first)), u)
        self.assertLessEqual(degree_of_table(values), 3)
        for h in linear_span([1 << 5, 1 << 6]):
            self.assertEqual(autocorrelation(values, h),
                             1 << t if h == 0 else 0)
        self.assertEqual(counts, survivor_counts)
        self.assertEqual(sum(v * v for v in counts.values()), 1 << t)
        accepted = sum(v * v for endpoint, v in counts.items()
                       if endpoint & (1 << 4))
        self.assertEqual(Fraction(accepted, 1 << t), Fraction(1, 8))
        self.assertEqual(sum(survivor_counts.values()), 1 << (n + gate_count))
        self.assertEqual(set(survivor_counts.values()), {1 << gate_count})


    def test_nonflat_actual_circuit(self) -> None:
        # H^3 CCZ H^3 has probabilities 9/16 at zero, 1/16 elsewhere.
        amplitudes = [sum(1 - 2 * (int(a == 7) ^ bit_dot(a, y))
                          for a in range(8)) for y in range(8)]
        probabilities = [Fraction(a * a, 64) for a in amplitudes]
        self.assertEqual(probabilities, [Fraction(9, 16)] + [Fraction(1, 16)] * 7)
        self.assertEqual(sum(p for y, p in enumerate(probabilities) if y & 1),
                         Fraction(1, 4))
        self.assertEqual(sum(probabilities), 1)


    def test_gold_permutation_affine_obstruction(self) -> None:
        # Independent checks of the finite-field ingredients used to prove
        # that Tr(a*b^3), with K the a-space, has no nonidentity global
        # endpoint-preserving affine sign-reversing involution for odd m>=5.
        # The actual no-involution conclusion is proved in the note; these
        # checks are not an enumeration of all affine maps in 2m variables.
        for m, modulus in [(5, 0b100101), (7, 0b10000011)]:
            q = [field_multiply(field_multiply(b, b, m, modulus),
                                b, m, modulus) for b in range(1 << m)]
            self.assertEqual(len(set(q)), 1 << m)
            for coefficient in range(1, 1 << m):
                values = [field_trace(field_multiply(coefficient, x, m, modulus),
                                      m, modulus) for x in q]
                self.assertEqual(degree_of_table(values), 2)
                self.assertEqual(signed_sum(values), 0)
                radical = [h for h in range(1 << m)
                           if all(values[x ^ h] ^ values[x] ^ values[h]
                                  ^ values[0] == 0 for x in range(1 << m))]
                self.assertEqual(len(radical), 2)
                r = next(h for h in radical if h)
                self.assertEqual(values[r], 1)
                self.assertEqual(field_multiply(coefficient, q[r], m, modulus), 1)
            if m == 5:
                for dimension, expected_count, expected_span in [
                    (2, 155, 8), (3, 155, 32), (4, 31, 32)
                ]:
                    spaces = all_binary_subspaces(m, dimension)
                    self.assertEqual(len(spaces), expected_count)
                    for space in spaces:
                        self.assertEqual(len(span_as_set({q[x] for x in space})),
                                         expected_span)


    def test_gold_optimal_degree_inverse_cube_involution(self) -> None:
        for m, modulus in [(5, 0b100101), (7, 0b10000011)]:
            size = 1 << m
            displacements = [field_power(b, size - 4, m, modulus)
                             for b in range(size)]
            self.assertEqual(displacements[0], 0)
            for b in range(1, size):
                self.assertNotEqual(displacements[b], 0)
                product = field_multiply(displacements[b],
                                         field_power(b, 3, m, modulus), m, modulus)
                self.assertEqual(product, 1)
                self.assertEqual(field_trace(product, m, modulus), 1)
            component_degrees = [degree_of_table([(value >> i) & 1
                                                   for value in displacements])
                                 for i in range(m)]
            self.assertEqual(max(component_degrees), m - 2)


def random_polynomial(rng: random.Random, n: int, degree: int) -> BooleanPolynomial:
    return BooleanPolynomial(n, [mask for mask in range(1 << n)
                                 if mask.bit_count() <= degree and rng.randrange(3) == 0])


def random_basis(rng: random.Random, n: int) -> list[int]:
    requested = rng.randrange(n + 1)
    basis: list[int] = []
    current = {0}
    while len(basis) < requested:
        vector = rng.randrange(1 << n)
        if vector not in current:
            basis.append(vector)
            current |= {x ^ vector for x in tuple(current)}
    return basis


class ExactEvaluatorChecks(unittest.TestCase):
    def test_quadratic_gauss_against_truth_tables(self) -> None:
        rng = random.Random(802131)
        for n in range(9):
            for _ in range(20):
                f = random_polynomial(rng, n, 2)
                expected = sum(1 - 2 * anf_eval(set(f.monomials), x)
                               for x in range(1 << n))
                self.assertEqual(quadratic_gauss_sum(f), expected,
                                 (n, f.monomials))


    def test_affine_substitution_against_truth_tables(self) -> None:
        rng = random.Random(654311)
        for n in range(7):
            for _ in range(12):
                f = random_polynomial(rng, n, 3)
                basis = random_basis(rng, n)
                origin = rng.randrange(1 << n)
                pullback = f.substitute_affine(origin, basis)
                for coefficients in range(1 << len(basis)):
                    point = origin
                    for j, vector in enumerate(basis):
                        if coefficients & (1 << j):
                            point ^= vector
                    self.assertEqual(pullback(coefficients),
                                     anf_eval(set(f.monomials), point))


def matrix_value(rows: tuple[int, ...] | list[int], vector: int) -> int:
    return sum(bit_dot(row, vector) << i for i, row in enumerate(rows))


class SuppliedAffineReductionChecks(unittest.TestCase):
    def check_reduction(self, f: BooleanPolynomial, endpoint_rows: tuple[int, ...],
                        endpoint_offset: int, matrix_rows: tuple[int, ...],
                        beta: int) -> None:
        reduction = apply_affine_cancellation(f, endpoint_rows, endpoint_offset,
                                              matrix_rows, beta)
        self.assertEqual(reduction.phase.n, f.n - 2 * reduction.rank)
        original = Counter()
        reduced = Counter()
        for u in range(1 << f.n):
            endpoint = endpoint_offset ^ matrix_value(endpoint_rows, u)
            original[endpoint] += 1 - 2 * anf_eval(set(f.monomials), u)
        lifted = set()
        for z in range(1 << reduction.phase.n):
            endpoint = reduction.endpoint_offset ^ matrix_value(reduction.endpoint_rows, z)
            reduced[endpoint] += 1 - 2 * reduction.phase(z)
            for fiber in range(1 << reduction.rank):
                u = reduction.lift_history(z, fiber)
                self.assertEqual(matrix_value(matrix_rows, u), beta)
                self.assertEqual(f(u), reduction.phase(z))
                self.assertEqual(endpoint_offset ^ matrix_value(endpoint_rows, u), endpoint)
                lifted.add(u)
        expected_fixed = {u for u in range(1 << f.n)
                          if matrix_value(matrix_rows, u) == beta}
        self.assertEqual(lifted, expected_fixed)
        for endpoint in range(1 << len(endpoint_rows)):
            self.assertEqual(original[endpoint],
                             (1 << reduction.rank) * reduced[endpoint])
            self.assertEqual(Fraction(original[endpoint] ** 2, 1 << f.n),
                             Fraction(reduced[endpoint] ** 2, 1 << reduction.phase.n))
        original_kernel = [u for u in range(1 << f.n)
                           if matrix_value(endpoint_rows, u) == 0]
        new_kernel = [z for z in range(1 << reduction.phase.n)
                      if matrix_value(reduction.endpoint_rows, z) == 0]
        self.assertEqual(len(original_kernel), 1 << reduction.original_kernel_dimension)
        self.assertEqual(len(new_kernel), 1 << reduction.reduced_kernel_dimension)
        self.assertEqual(len({matrix_value(matrix_rows, u) for u in original_kernel}),
                         1 << reduction.rank_on_kernel)

    def test_rank_two_cubic_strict_extension(self) -> None:
        # f=a1*b1+a1*b2+a2*b2+w*(a1*b2+a2*b1).  The rank-two
        # affine rule removes four coordinates despite a zero common radical.
        f = BooleanPolynomial(5, [5, 9, 10, 25, 22])
        values = [anf_eval(set(f.monomials), u) for u in range(32)]
        self.assertEqual(degree_of_table(values), 3)
        for h in range(4):
            self.assertEqual(autocorrelation(values, h), 32 if h == 0 else 0)
        radical = [h for h in range(32)
                   if all(third_difference(values, h, 1 << i, 1 << j) == 0
                          for i in range(5) for j in range(i + 1, 5))]
        self.assertEqual(radical, [0])
        self.assertEqual(common_cubic_radical(f).dimension, 0)
        for u in range(32):
            b = (u >> 2) & 3
            tau = u ^ b
            self.assertEqual(values[u] ^ values[tau], int(b != 0))
        endpoint_sums = [sum(1 - 2 * values[a | (endpoint << 2)]
                             for a in range(4)) for endpoint in range(8)]
        self.assertEqual(endpoint_sums, [4, 0, 0, 0, 4, 0, 0, 0])
        self.check_reduction(f, (4, 8, 16), 0, (4, 8, 0, 0, 0), 0)
        reduction = apply_affine_cancellation(f, (4, 8, 16), 0, (4, 8, 0, 0, 0), 0)
        self.assertEqual(reduction.rank, 2)
        self.assertEqual(reduction.phase.n, 1)
        self.assertEqual(reduction.phase.monomials, frozenset())

    def test_supplied_affine_reductions_preserve_amplitudes(self) -> None:
        cases = [
            (BooleanPolynomial(2, [3]), (2,), 0, (2, 0), 0),
            (BooleanPolynomial(2, [3, 1]), (2,), 0, (2, 0), 1),
            (BooleanPolynomial(2, [3]), (), 0, (2, 0), 0),
            (BooleanPolynomial(2, [3]), (2, 2, 0), 5, (2, 0), 0),
            (BooleanPolynomial(4, [5, 9, 10]), (4, 8), 0, (4, 8, 0, 0), 0),
            (BooleanPolynomial(3, [7]), (1, 2, 4), 3, (0, 0, 0), 0),
        ]
        for epsilon in [0, 1, 5, 7]:
            values = [cubic_core(u & 7, (u >> 3) ^ epsilon) for u in range(64)]
            cases.append((BooleanPolynomial(6, truth_anf(values)), (8, 16, 32),
                          3, (8, 16, 32, 0, 0, 0), epsilon))
        values = [cubic_core(u & 7, ((u >> 3) & 7) ^ 5) ^ int((u >> 6) == 7)
                  for u in range(512)]
        cases.append((BooleanPolynomial(9, truth_anf(values)), (8, 16, 32, 64, 128, 256),
                      21, (8, 16, 32, 0, 0, 0, 0, 0, 0), 5))
        # Conjugate a rank-three example by a nontrivial invertible linear
        # coordinate change, so no implementation can rely on the block layout.
        f, rows, offset, matrix, beta = cases[7]
        columns = [(1 << i) | ((1 << (i - 1)) if i else 0) for i in range(f.n)]
        def change(u: int) -> int:
            answer = 0
            for i, column in enumerate(columns):
                if u & (1 << i):
                    answer ^= column
            return answer
        inverse = {change(u): u for u in range(1 << f.n)}
        transformed = BooleanPolynomial(f.n, truth_anf([f(inverse[v])
                                                         for v in range(1 << f.n)]))
        transformed_rows = tuple(sum(bit_dot(row, inverse[1 << j]) << j
                                     for j in range(f.n)) for row in rows)
        image_columns = [change(matrix_value(matrix, inverse[1 << j]))
                         for j in range(f.n)]
        transformed_matrix = tuple(sum(((column >> i) & 1) << j
                                       for j, column in enumerate(image_columns))
                                   for i in range(f.n))
        cases.append((transformed, transformed_rows, offset, transformed_matrix, change(beta)))
        self.assertEqual(len(cases), 12)
        for case in cases:
            self.check_reduction(*case)

    def test_invalid_affine_certificates_are_rejected(self) -> None:
        q = BooleanPolynomial(2, [3])
        invalid_cases = [
            (q, (2,), 0, (2,), 0),                # wrong matrix dimension
            (q, (2,), 0, (1, 2), 0),             # M^2 != 0
            (q, (2,), 0, (2, 0), 2),             # M*beta != 0
            (q, (1,), 0, (2, 0), 0),             # A*M != 0
            (q, (1,), 0, (0, 0), 1),             # A*beta != 0
            (BooleanPolynomial(2, [1]), (2,), 0, (0, 0), 1),  # no fixed locus
            (BooleanPolynomial(2, []), (2,), 0, (2, 0), 0),   # no phase flip
            (BooleanPolynomial(2, [1]), (2,), 0, (2, 0), 0),  # no phase descent
            (BooleanPolynomial(4, [15]), (), 0, (0, 0, 0, 0), 0),  # degree > 3
        ]
        for case in invalid_cases:
            with self.assertRaises(ValueError):
                apply_affine_cancellation(*case)


def direct_circuit_numerators(qubits: int, gates: list[tuple], initial: int = 0) -> tuple[list[int], int]:
    """Integer state propagation with the common scale 2**(-H_count/2)."""
    state = [int(x == initial) for x in range(1 << qubits)]
    hadamards = 0
    for name, *wires in gates:
        if name == "H":
            bit = 1 << wires[0]
            old = state
            state = [0] * len(old)
            for x in range(len(old)):
                if not x & bit:
                    state[x] = old[x] + old[x | bit]
                    state[x | bit] = old[x] - old[x | bit]
            hadamards += 1
        else:
            mask = sum(1 << wire for wire in wires)
            state = [-value if x & mask == mask else value for x, value in enumerate(state)]
    return state, hadamards


class StandaloneAlgorithmChecks(unittest.TestCase):
    def test_circuit_extraction_and_balance(self) -> None:
        rng = random.Random(876103)
        for initial in range(8):
            for _ in range(5):
                gates = []
                for _ in range(7):
                    name = rng.choice(("H", "Z", "CZ", "CCZ"))
                    arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}[name]
                    gates.append((name, *rng.sample(range(3), arity)))
                history = extract_real_history(3, gates, initial=initial)
                direct, count = direct_circuit_numerators(3, gates, initial)
                self.assertEqual(history.phase.n, count)
                accumulated = [0] * 8
                values = [history.phase(u) for u in range(1 << count)]
                for u, value in enumerate(values):
                    accumulated[history.endpoint(u)] += 1 - 2 * value
                self.assertEqual(accumulated, direct)
                for h in history.kernel.points():
                    self.assertEqual(autocorrelation(values, h), (1 << count) if h == 0 else 0)

    def test_terminal_parity_against_independent_circuits(self) -> None:
        cases = [
            (1, [("H", 0), ("H", 0)], 0),
            (1, [("H", 0), ("Z", 0), ("H", 0)], 0),
            (2, [("H", 0), ("H", 1), ("CZ", 0, 1), ("H", 0)], 3),
            (3, [("H", i) for i in range(3)] + [("CCZ", 0, 1, 2)] + [("H", i) for i in range(3)], 0),
        ]
        for qubits, gates, initial in cases:
            history = extract_real_history(qubits, gates, initial=initial)
            numerators, h = direct_circuit_numerators(qubits, gates, initial)
            for mask in range(1 << qubits):
                expected = Fraction(sum((-1 if bit_dot(mask, y) else 1) * a * a
                                        for y, a in enumerate(numerators)), 1 << h)
                self.assertEqual(evaluate_terminal_parity(history, mask), expected)

    def test_rank_one_finder_and_target_offset_transport(self) -> None:
        for external_offset in (0, 1):
            history = History(BooleanPolynomial(2, [3, 1]), (2,), external_offset)
            certificate = find_rank_one_certificate(history)
            self.assertIsNotNone(certificate)
            result = apply_sequence(history, [certificate])
            self.assertEqual(result.history.phase.n, 0)
            self.assertEqual(result.history.endpoint_offset, 1 ^ external_offset)
            self.assertEqual(evaluate_terminal_parity(history, 1),
                             evaluate_terminal_parity(result.history, 1))
            self.assertEqual(evaluate_terminal_parity(result.history, 1),
                             -1 if external_offset == 0 else 1)
        self.assertIsNone(find_rank_one_certificate(rank_three_block_family(1)))

    def test_separated_block_finder_and_spectators(self) -> None:
        for blocks in (1, 2, 4, 8):
            history = rank_three_block_family(blocks)
            self.assertEqual(common_cubic_radical(history.phase).dimension, 0)
            result = reduce_separated_blocks(history)
            self.assertEqual(len(result.reductions), blocks)
            self.assertEqual(result.history.phase.n, 0)
            self.assertEqual(result.history.kernel.dimension, 0)
            self.assertEqual(result.history.endpoint_offset, 0)
            self.assertTrue(all(row == 0 for row in result.history.endpoint_rows))
            self.assertEqual(evaluate_terminal_parity(result.history, (1 << (3 * blocks)) - 1), 1)
        history = rank_three_block_family(2, spectator_phase=BooleanPolynomial(3, [7, 1]))
        result = reduce_separated_blocks(history)
        self.assertEqual(result.history.phase.n, 3)
        self.assertEqual(result.history.kernel.dimension, 0)
        self.assertEqual(evaluate_terminal_parity(result.history, (1 << 6) - 1), 1)
        self.assertEqual(evaluate_terminal_parity(result.history, 1 << 6), 0)

    def test_block_finder_under_coordinate_permutation(self) -> None:
        history = rank_three_block_family(2)
        rng = random.Random(561973)
        permutation = list(range(12))
        rng.shuffle(permutation)
        columns = tuple(1 << i for i in permutation)
        phase = history.phase.substitute_affine(0, columns)
        rows = tuple(sum(bit_dot(row, column) << j for j, column in enumerate(columns))
                     for row in history.endpoint_rows)
        result = reduce_separated_blocks(History(phase, rows))
        self.assertEqual(len(result.reductions), 2)
        self.assertEqual(result.history.phase.n, 0)
        self.assertEqual(evaluate_terminal_parity(result.history, 63), 1)

    def test_finder_does_not_assume_endpoint_preservation(self) -> None:
        core = rank_three_block_family(1)
        exposed = History(core.phase, tuple(1 << i for i in range(6)))
        self.assertIsNone(find_separated_rank_three_certificate(exposed))

    def test_terminal_work_cap_and_productivity(self) -> None:
        history = rank_three_block_family(1)
        with self.assertRaises(WorkLimitExceeded):
            evaluate_terminal_parity(history, 1, max_sectors=7)
        with self.assertRaises(ValueError):
            evaluate_terminal_parity(history, 1, max_sectors=-1)
        with self.assertRaises(ValueError):
            apply_sequence(history, [AffineCertificate((0,) * 6)])

    def test_large_quadratic_elimination_without_history_enumeration(self) -> None:
        # 80 variables: explicit signed enumeration would have 2**80 terms.
        phase = BooleanPolynomial(80, [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(40)])
        self.assertEqual(quadratic_gauss_sum(phase), 1 << 40)


class ExactSamplingChecks(unittest.TestCase):
    @staticmethod
    def nonflat_circuit() -> tuple[History, list[int]]:
        gates = ([("H", i) for i in range(3)] + [("CCZ", 0, 1, 2)]
                 + [("H", i) for i in range(3)])
        amplitudes, _ = direct_circuit_numerators(3, gates, 0)
        return extract_real_history(3, gates), amplitudes

    def test_affine_endpoint_masses_against_independent_amplitudes(self) -> None:
        history, amplitudes = self.nonflat_circuit()
        for mask in range(8):
            for rhs in (0, 1):
                expected = sum(a * a for y, a in enumerate(amplitudes)
                               if bit_dot(mask, y) == rhs)
                self.assertEqual(endpoint_mass_numerator(history, [(mask, rhs)]), expected)
        for length in range(4):
            for prefix in range(1 << length):
                conditions = [(1 << j, (prefix >> j) & 1) for j in range(length)]
                expected = sum(a * a for y, a in enumerate(amplitudes)
                               if y & ((1 << length) - 1) == prefix)
                self.assertEqual(endpoint_mass_numerator(history, conditions), expected)
        self.assertEqual(endpoint_mass_numerator(history, [(1, 0), (1, 1)]), 0)
        self.assertEqual(endpoint_mass_numerator(history), 64)

    def test_every_random_ticket_matches_nonuniform_law(self) -> None:
        history, amplitudes = self.nonflat_circuit()
        outcomes: Counter[int] = Counter()
        requested = []
        for ticket in range(64):
            def source(bits: int, ticket: int = ticket) -> int:
                requested.append(bits)
                return ticket
            outcomes[sample_terminal_endpoint(history, draw_bits=source)] += 1
        self.assertEqual(outcomes, Counter({y: a * a for y, a in enumerate(amplitudes)}))
        self.assertEqual(outcomes[0], 36)
        self.assertEqual(requested, [6] * 64)

    def test_offsets_redundant_outputs_and_quotient_sampling(self) -> None:
        base = rank_three_block_family(1, spectator_phase=BooleanPolynomial(2, [3]))
        history = History(base.phase,
                          base.endpoint_rows + (base.endpoint_rows[-1], 0), 0b1010110)
        reduced = reduce_separated_blocks(history).history
        masses: Counter[int] = Counter()
        sums: Counter[int] = Counter()
        for u in range(1 << history.phase.n):
            sums[history.endpoint(u)] += 1 - 2 * history.phase(u)
        for ticket in range(1 << reduced.phase.n):
            masses[sample_terminal_endpoint(reduced, draw_bits=lambda n, x=ticket: x)] += 1
        self.assertEqual({y: Fraction(c, 1 << reduced.phase.n) for y, c in masses.items()},
                         {y: Fraction(a * a, 1 << history.phase.n)
                          for y, a in sums.items() if a})
        trivial = History(BooleanPolynomial(0), (0, 0), 3)
        self.assertEqual(sample_terminal_endpoint(
            trivial, draw_bits=lambda _: self.fail("zero-dimensional source was called")), 3)

    def test_sampling_budget_normalization_and_large_output(self) -> None:
        history, _ = self.nonflat_circuit()
        source = lambda _: self.fail("randomness was consumed before a failed precheck")
        with self.assertRaises(WorkLimitExceeded):
            sample_terminal_endpoint(history, draw_bits=source, max_gauss_calls=31)
        with self.assertRaises(WorkLimitExceeded):
            endpoint_mass_numerator(history, max_sectors=7)
        for phase in (BooleanPolynomial(1), BooleanPolynomial(1, [1])):
            with self.assertRaises(ValueError):
                sample_terminal_endpoint(History(phase, (0,)), draw_bits=source)
        with self.assertRaises(ValueError):
            sample_terminal_endpoint(history, draw_bits=lambda _: 64)
        with self.assertRaises(ValueError):
            sample_terminal_endpoint(history, max_gauss_calls=-1)
        large = History(BooleanPolynomial(40, [7, 56]), tuple(1 << i for i in range(40)))
        with patch("cancellation.quadratic_gauss_sum", wraps=quadratic_gauss_sum) as calls:
            self.assertEqual(sample_terminal_endpoint(large, draw_bits=lambda n: 0,
                                                      max_gauss_calls=41), 0)
            self.assertEqual(calls.call_count, 41)


class RecordingResult(unittest.TextTestResult):
    def __init__(self, *args: object, **kwargs: object) -> None:
        super().__init__(*args, **kwargs)
        self.executed_tests: list[str] = []

    def startTest(self, test: unittest.TestCase) -> None:
        self.executed_tests.append(test.id().removeprefix("__main__."))
        super().startTest(test)


def main() -> None:
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--json", type=Path, help="write the actual unittest outcome as JSON")
    args, remaining = parser.parse_known_args()
    runner = unittest.TextTestRunner(verbosity=2, resultclass=RecordingResult)
    program = unittest.main(argv=[sys.argv[0], *remaining], testRunner=runner, exit=False)
    result = program.result
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({
            "schema_version": 1,
            "manuscript": "M1",
            "implementation": "code/affine_cancellation/cancellation.py",
            "suite": "tests/affine_cancellation/test_cancellation.py",
            "success": result.wasSuccessful(),
            "tests_run": result.testsRun,
            "failure_count": len(result.failures),
            "error_count": len(result.errors),
            "skipped_count": len(result.skipped),
            "executed_tests": result.executed_tests,
            "failures": [test.id() for test, _ in result.failures],
            "errors": [test.id() for test, _ in result.errors],
            "scope": "Exact finite independent checks and declared scalable algorithms; no universal discovery or novelty claim.",
        }, indent=2) + "\n", encoding="utf-8")
    raise SystemExit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()

