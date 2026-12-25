"""Independent finite checks for Volume II's adaptive hybrid constructions.

Run: python -m unittest discover -s tests/volume2 -p test_volume2_adaptive.py -v
Dense enumeration is confined to this small oracle; the runtime never uses it.
"""
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "controlled_contraction"))

from controlled_adaptive import (
    adaptive_simulate, evaluate_selected, interaction_components, parity_cone,
    sample_component_ticket, simulate_certified, simulate_components,
    verify_cap_failure,
)


def dense_step(values, gate):
    out = list(values)
    if gate[0] == "H":
        bit = 1 << gate[1]
        for x in range(len(values)):
            if not x & bit:
                out[x] = values[x] + values[x | bit]
                out[x | bit] = values[x] - values[x | bit]
    else:
        mask = sum(1 << i for i in gate[1:])
        for x, value in enumerate(values):
            if x & mask == mask:
                out[x] = -value
    return out


def dense_circuit(n, gates, input_bits=0):
    values = [int(x == input_bits) for x in range(1 << n)]
    for gate in gates:
        values = dense_step(values, gate)
    return values


def matrix_rank(matrix):
    A = [list(map(F, row)) for row in matrix]
    rank = 0
    for column in range(len(A[0])):
        pivot = next((i for i in range(rank, len(A)) if A[i][column]), None)
        if pivot is None:
            continue
        A[rank], A[pivot] = A[pivot], A[rank]
        scale = A[rank][column]
        A[rank] = [x / scale for x in A[rank]]
        for i in range(rank + 1, len(A)):
            scale = A[i][column]
            A[i] = [x - scale * y for x, y in zip(A[i], A[rank])]
        rank += 1
    return rank


def dense_is_gaussian(values):
    support = [i for i, value in enumerate(values) if value]
    if not support:
        return True
    origin, scalar = support[0], values[support[0]]
    basis, span = [], {0}
    for point in support:
        delta = point ^ origin
        if delta not in span:
            basis.append(delta)
            span |= {x ^ delta for x in span}
    if len(support) != len(span) or any(values[x] not in (scalar, -scalar) for x in support):
        return False
    signs = []
    for mask in range(1 << len(basis)):
        point = origin
        for i, direction in enumerate(basis):
            if mask >> i & 1:
                point ^= direction
        signs.append(int(values[point] == -scalar))
    for i in range(len(basis)):
        for mask in range(len(signs)):
            if mask >> i & 1:
                signs[mask] ^= signs[mask ^ (1 << i)]
    return all(not coefficient or mask.bit_count() <= 2
               for mask, coefficient in enumerate(signs))


def dense_first_failure(n, gates, k, R, input_bits=0):
    values = [int(x == input_bits) for x in range(1 << n)]
    gap = 0
    for t, gate in enumerate(gates, 1):
        values = dense_step(values, gate)
        gap += gate[0] == "CCZ"
        if dense_is_gaussian(values):
            gap = 0
        chi = max((matrix_rank([[values[x | (y << cut)]
                                 for y in range(1 << (n - cut))]
                                for x in range(1 << cut)])
                   for cut in range(1, n)), default=1)
        if gap > k and chi > R:
            return t, gap, values
    return None


class AdaptiveHybridTests(unittest.TestCase):
    def test_complete_caps_against_independent_prefix_oracle(self):
        rng = random.Random(6209)
        alphabet = [("H", 0), ("H", 1), ("H", 2), ("Z", 0),
                    ("CZ", 0, 2), ("CCZ", 0, 1, 2)]
        for trial in range(8):
            gates = [("H", i) for i in range(3)] + [rng.choice(alphabet) for _ in range(5)]
            if trial % 2 == 0:
                gates += [("CCZ", 0, 1, 2)]
            input_bits = trial % 8
            for k, R in ((0, 1), (0, 2), (1, 1)):
                expected = dense_first_failure(3, gates, k, R, input_bits)
                result = simulate_certified(3, gates, k=k, R=R,
                                            input_bits=input_bits, parity=5)
                self.assertEqual(result["status"] == "outside_cover", expected is not None)
                if expected:
                    t, gap, values = expected
                    certificate = result["certificate"]
                    self.assertEqual((certificate.prefix, certificate.gap), (t, gap))
                    self.assertEqual(len(certificate.minor), R + 1)
                    self.assertEqual(matrix_rank(certificate.minor), R + 1)
                    self.assertEqual(certificate.minor, tuple(tuple(
                        F(values[x | (y << certificate.rank_cut)])
                        for y in certificate.columns) for x in certificate.rows))
                    self.assertTrue(verify_cap_failure(3, gates, certificate,
                                                       input_bits=input_bits))
                else:
                    values = dense_circuit(3, gates, input_bits)
                    h = sum(g[0] == "H" for g in gates)
                    self.assertEqual(result["value"], F(sum(v * v * (-1) ** ((x & 5).bit_count() % 2)
                        for x, v in enumerate(values)), 1 << h))

    def test_failure_tampering_and_restart_accounting(self):
        gates = [("H", i) for i in range(3)] + [("CCZ", 0, 1, 2)]
        result = simulate_certified(3, gates, k=0, R=1)
        certificate = result["certificate"]
        self.assertFalse(verify_cap_failure(3, gates, replace(certificate, gap=2)))
        self.assertFalse(verify_cap_failure(3, gates + [("Z", 0)], certificate))
        self.assertEqual(adaptive_simulate(3, gates, max_stage=0)["status"], "stage_limit")
        out = adaptive_simulate(3, gates)
        self.assertEqual(out["successful_stage"], 1)
        self.assertEqual([a["status"] for a in out["attempts"]], ["outside_cover", "exact"])
        self.assertEqual(out["attempts"][0]["certificate"], certificate)
        self.assertEqual(out["attempts"][0]["prefixes_examined"], len(gates))
        self.assertEqual(out["value"], 0)

    def test_constructed_factors_strictly_improve_global_cover(self):
        bell = [("H", 0), ("H", 2), ("CZ", 0, 2), ("H", 2),
                ("H", 1), ("H", 3), ("CZ", 1, 3), ("H", 3)]
        triples = [("H", i) for i in range(4, 10)] + [("CCZ", 4, 5, 6), ("CCZ", 7, 8, 9)]
        gates = bell + triples
        global_result = simulate_certified(10, gates, k=1, R=2)
        self.assertEqual(global_result["status"], "outside_cover")
        self.assertEqual(interaction_components(10, gates),
                         ((0, 2), (1, 3), (4, 5, 6), (7, 8, 9)))
        out = simulate_components(10, gates, parity=(1 << 0) | (1 << 2), max_stage=1)
        self.assertEqual(out["status"], "exact")
        self.assertEqual(out["value"], 1)
        self.assertEqual([item["successful_stage"] for item in out["components"]], [0, 0, 1, 1])

    def test_factorized_ticket_sampling_matches_integer_counts(self):
        gates = [("H", i) for i in range(3)] + [("CCZ", 0, 1, 2)]
        gates += [("H", i) for i in range(4)]
        out = simulate_components(4, gates, input_bits=8, parity=9)
        values = dense_circuit(4, gates, input_bits=8)
        counts = [0] * 16
        for ticket in range(1 << out["hadamards"]):
            counts[sample_component_ticket(out, ticket)] += 1
        self.assertEqual(counts, [v * v for v in values])
        self.assertEqual(out["value"], F(sum(v * v * (-1) ** ((x & 9).bit_count() % 2)
            for x, v in enumerate(values)), 1 << out["hadamards"]))

    def test_backward_cone_and_irrelevant_components(self):
        gates = [("H", 0), ("H", 0)] + [("H", i) for i in (1, 2, 3)]
        gates += [("CCZ", 1, 2, 3)]
        self.assertEqual(adaptive_simulate(4, gates, max_stage=0)["status"], "stage_limit")
        selected = evaluate_selected(4, gates, input_bits=1, parity=1, max_stage=0)
        self.assertEqual(selected["status"], "exact")
        self.assertEqual(selected["value"], -1)
        self.assertEqual(selected["cone"]["wires"], (0,))
        self.assertEqual(selected["cone"]["removed_gates"], 4)
        partial = simulate_components(4, gates, parity=1, max_stage=0, retain_all=False)
        self.assertEqual(partial["status"], "exact")
        self.assertEqual(partial["components"][-1]["status"], "irrelevant")
        with self.assertRaises(ValueError):
            sample_component_ticket(partial, 0)
        self.assertEqual(evaluate_selected(4, gates, parity=0, max_stage=0)["value"], 1)
        # A late gate disjoint from the selected output disappears even when
        # the complete interaction graph is connected by an earlier gate.
        connected = [("H", 0), ("H", 1), ("CZ", 0, 1), ("H", 1)]
        cone = parity_cone(2, connected, parity=1)
        self.assertEqual(cone["gate_indices"], (0, 1, 2))
        self.assertEqual(evaluate_selected(2, connected, parity=1)["value"],
                         adaptive_simulate(2, connected, parity=1)["value"])

    def test_boundaries_and_invalid_inputs(self):
        for n in (1, 2, 3):
            out = adaptive_simulate(n, [], input_bits=(1 << n) - 1, parity=1)
            self.assertEqual(out["value"], -1)
            self.assertEqual(out["successful_stage"], 0)
        for kwargs in ({"k": -1, "R": 1}, {"k": 0, "R": 0}):
            with self.assertRaises(ValueError):
                simulate_certified(2, [], **kwargs)
        with self.assertRaises(ValueError):
            adaptive_simulate(3, [("CCZ", 0, 0, 1)])
        with self.assertRaises(ValueError):
            adaptive_simulate(1, [], max_stage=-1)


if __name__ == "__main__":
    unittest.main()
