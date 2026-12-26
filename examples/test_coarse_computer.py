"""Exact checks of the examples, with no sampled or floating-point comparisons."""

from collections import Counter
import unittest

from coarse_computer import (
    CIRCUIT, Pairs, Tickets, compare, parity_experiment, parity_records, run, tapes,
)


class TestParityRecords(unittest.TestCase):
    def test_same_report_different_updates(self):
        preserved = parity_records(read_both=False)
        resolved = parity_records(read_both=True)
        self.assertEqual(preserved, {(p, x, x): 4 for p, x in tapes(2)})
        self.assertEqual(resolved, {record: 2 for record in tapes(3)})
        self.assertEqual(sum(abs(preserved[v] - resolved[v]) for v in tapes(3)), 16)


class TestPairs(unittest.TestCase):
    def test_preparation_and_update_laws(self):
        # Compare all four physical bits, conditional on any reported outcome.
        for basis in ("Z", "X"):
            for value in (0, 1):
                for gate in ("H", "X", "Z", "MZ", "MX"):
                    with self.subTest(basis=basis, value=value, gate=gate):
                        actual = Counter()
                        for tape in tapes(4):
                            device = Pairs(basis, value, tape)
                            result = device.step(gate)
                            actual[(result, *device.q, *device.p)] += 1
                        if gate.startswith("M"):
                            target = gate[1]
                            possible = (value,) if basis == target else (0, 1)
                            branches = [(b, target, b) for b in possible]
                        elif gate == "H":
                            branches = [(None, "X" if basis == "Z" else "Z", value)]
                        else:
                            branches = [(None, basis, value ^ (gate != basis))]
                        expected = Counter()
                        for report, target, fixed in branches:
                            for a, b, c, d in tapes(4):
                                parity = a ^ b if target == "Z" else c ^ d
                                if parity == fixed:
                                    expected[report, a, b, c, d] = 2 // len(branches)
                        self.assertEqual(actual, expected)

    def test_measurement_changes_the_continuation(self):
        for a, phase in tapes(2):
            self.assertEqual(parity_experiment(a, phase, False), {(a ^ phase,): 16})
            self.assertEqual(parity_experiment(a, phase, True), dict.fromkeys(tapes(2), 8))

    def test_feedback(self):
        program = [("H",), ("MZ",), lambda r: ("X",) if r[0] else ("Z",), ("MZ",)]
        records = Counter(run(Pairs("Z", 0, t), program) for t in tapes(5))
        self.assertEqual(records, {(0, 0): 16, (1, 0): 16})


class TestTickets(unittest.TestCase):
    def test_three_independent_counts(self):
        raw, signed, measured = compare()
        for x in tapes(3):
            # The final Walsh sum changes at one input, 111.
            expected = (8 if not any(x) else 0) - 2 * (-1) ** sum(x)
            self.assertEqual(raw[x], 8)
            self.assertEqual(signed[x], expected)
            self.assertEqual(measured[x], expected ** 2)

    def test_no_missing_or_duplicated_tickets(self):
        for length in range(len(CIRCUIT) + 1):
            prefix = CIRCUIT[:length]
            actual = Counter()
            for tape in tapes(sum(op[0] == "H" for op in prefix)):
                device = Tickets(3, tape)
                run(device, prefix)
                actual[device.address, device.rank] += 1
            expected = {(x, k): 1 for x, a in enumerate(device.counts)
                        for k in range(a * a)}
            self.assertEqual(actual, expected)

    def test_feedback_after_projection(self):
        # An entangled pair has matching first two reports. Using the first
        # report to reset the partner allows a later H to toss a fair coin.
        program = [
            ("H", 0), ("CX", 0, 1), ("MZ", 0), ("MZ", 1),
            lambda r: ("X", 1) if r[0] else ("Z", 1),
            ("MZ", 1), ("H", 1), ("MZ", 1),
        ]
        records = Counter(run(Tickets(2, t), program) for t in tapes(2))
        self.assertEqual(records, {(a, a, 0, b): 1 for a, b in tapes(2)})

    def test_continuation_after_unequal_branches(self):
        # Project one wire after the CCZ circuit. The low and high branches
        # have 48 and 16 tickets. The high branch gets a phase correction.
        program = CIRCUIT + (
            ("MZ", 2), lambda r: ("CZ", 0, 1) if r[0] else ("Z", 2),
            ("H", 0), ("MZ", 1), ("MZ", 0),
        )
        records = Counter(run(Tickets(3, t), program) for t in tapes(7))
        # Low branch (6,2,2,-2) -> (8,4,0,4).
        # High branch (2,-2,-2,2) -> (2,-2,-2,-2) -> (0,4,-4,0).
        self.assertEqual(records, {(0, 0, 0): 64, (0, 0, 1): 16,
                                   (0, 1, 1): 16, (1, 0, 1): 16, (1, 1, 0): 16})


if __name__ == "__main__":
    unittest.main()
