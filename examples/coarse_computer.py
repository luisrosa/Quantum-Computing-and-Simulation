"""Two small classical machines and a signed-history comparison. Python 3.10+."""

from collections import Counter
from itertools import product


def tapes(length):
    """Enumerate fair bit tapes. Each tape has weight 2**(-length)."""
    return product((0, 1), repeat=length)


def run(machine, program):
    """The controller receives only the outcomes reported so far.

    Each slot in the program is an instruction or a function of the record.
    One slot takes one logical tick, regardless of implementation cost.
    """
    record = ()
    for slot in program:
        command = slot(record) if callable(slot) else slot
        outcome = machine.step(*command)
        if outcome is not None:
            record += (outcome,)
    return record


class Pairs:
    """Encode the four rays by fixing one parity and randomizing the other."""

    def __init__(self, basis, value, tape):
        if basis not in ("Z", "X") or value not in (0, 1):
            raise ValueError("Choose a basis Z or X and a bit.")
        self.bits = iter(tape)
        fixed = self.encode(value)
        other = self.encode(next(self.bits))
        self.q, self.p = (fixed, other) if basis == "Z" else (other, fixed)

    def encode(self, value):
        mask = next(self.bits)
        return [mask, mask ^ value]

    def step(self, gate):
        if gate == "X":
            self.q[1] ^= 1
        elif gate == "Z":
            self.p[1] ^= 1
        elif gate == "H":
            self.q, self.p = self.p, self.q
        elif gate == "MZ":
            self.p[1] ^= next(self.bits)
            return self.q[0] ^ self.q[1]
        elif gate == "MX":
            self.q[1] ^= next(self.bits)
            return self.p[0] ^ self.p[1]
        else:
            raise ValueError(gate)


def parity_experiment(a, phase, measure):
    program = [("H",)]
    if phase:
        program.append(("Z",))
    if measure:
        program.append(("MZ",))
    program.extend([("H",), ("MZ",)])
    # Three initialization bits, then one refresh bit for each measurement.
    return Counter(run(Pairs("Z", a, tape), program) for tape in tapes(4 + measure))


def partners(size, bit):
    """Pairs ordered with the target bit clear, then set."""
    for low in range(size):
        if not low & bit:
            yield low, low | bit


class Tickets:
    """Exact dense simulation starting at zero. Wire 0 is least significant.

    For each possible measurement transcript the entries are unnormalized
    signed numerators. Each address holds the square of its entry in tickets.
    The run carries only one ticket, but the device keeps the full table.
    """

    def __init__(self, wires, tape):
        if not 1 <= wires <= 12:
            raise ValueError("Use 1 to 12 wires for this small demonstration.")
        self.wires = wires
        self.bits = iter(tape)
        self.counts = [1] + [0] * ((1 << wires) - 1)
        self.address = self.rank = 0

    def hadamard(self, bit):
        low = self.address & ~bit
        a, b = self.counts[low], self.counts[low | bit]
        # Concatenate both old blocks, double, then split the new range.
        index = self.rank + (a * a if self.address & bit else 0)
        index = 2 * index + next(self.bits)
        split = (a + b) ** 2
        if index < split:
            self.address, self.rank = low, index
        else:
            self.address, self.rank = low | bit, index - split
        for x, y in partners(len(self.counts), bit):
            a, b = self.counts[x], self.counts[y]
            self.counts[x], self.counts[y] = a + b, a - b

    def step(self, gate, *wires):
        arity = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3, "X": 1, "CX": 2, "MZ": 1}
        if (arity.get(gate) != len(wires) or len(set(wires)) != len(wires)
                or any(w < 0 or w >= self.wires for w in wires)):
            raise ValueError((gate, wires))
        bit = 1 << wires[-1]
        if gate == "H":
            self.hadamard(bit)
        elif gate in ("Z", "CZ", "CCZ"):
            mask = sum(1 << w for w in wires)
            for x in range(len(self.counts)):
                if x & mask == mask:
                    self.counts[x] *= -1
        elif gate in ("X", "CX"):
            control = 0 if gate == "X" else 1 << wires[0]
            for x, y in partners(len(self.counts), bit):
                if x & control == control:
                    self.counts[x], self.counts[y] = self.counts[y], self.counts[x]
            if self.address & control == control:
                self.address ^= bit
        elif gate == "MZ":
            outcome = self.address & bit
            for x in range(len(self.counts)):
                if x & bit != outcome:
                    self.counts[x] = 0
            return int(bool(outcome))


LAYER = (("H", 0), ("H", 1), ("H", 2))
CIRCUIT = LAYER + (("CCZ", 0, 1, 2),) + LAYER
READ = (("MZ", 2), ("MZ", 1), ("MZ", 0))


def signed_path(tape):
    """One history in the three-wire experiment, independent of Tickets."""
    x = [0, 0, 0]
    h = 0
    bits = iter(tape)
    for layer in (0, 1):
        for j in range(3):
            y = next(bits)
            h ^= x[j] & y
            x[j] = y
        if layer == 0:
            h ^= x[0] & x[1] & x[2]
    return tuple(reversed(x)), (-1) ** h


def parity_records(*, read_both):
    """Return counts of (reported parity, final first bit, final second bit)."""
    counts = Counter()
    for tape in tapes(4):
        device = Tickets(3, tape)
        device.step("H", 0)
        device.step("H", 1)
        if read_both:
            # Erase the two individual labels from the record only.
            parity = device.step("MZ", 0) ^ device.step("MZ", 1)
        else:
            # The initially zero third wire receives just the parity.
            device.step("CX", 0, 2)
            device.step("CX", 1, 2)
            parity = device.step("MZ", 2)
        device.step("H", 0)
        device.step("H", 1)
        counts[parity, device.step("MZ", 0), device.step("MZ", 1)] += 1
    return counts


def compare():
    arrivals, signed, measured = Counter(), Counter(), Counter()
    for tape in tapes(6):
        address, sign = signed_path(tape)
        arrivals[address] += 1
        signed[address] += sign
        measured[run(Tickets(3, tape), CIRCUIT + READ)] += 1
    return arrivals, signed, measured


if __name__ == "__main__":
    print("Start at 0. Fractions are exact over all tapes.")
    for phase in (0, 1):
        for measure in (False, True):
            hist = parity_experiment(0, phase, measure)
            ones = sum(n for record, n in hist.items() if record[-1])
            print(f"phase={phase}  middle measurement={measure!s:5}  "
                  f"final ones={ones}/{hist.total()}")
    print("\nH on three wires, CCZ, H on three wires (64 tapes)")
    print("address   arrivals   signed sum   measured tickets")
    raw, sums, measurements = compare()
    for x in tapes(3):
        print(f"{''.join(map(str, x)):>7}   {raw[x]:8}   "
              f"{sums[x]:10}   {measurements[x]:16}")

    print("\nSame parity report, different continuations")
    for read_both in (False, True):
        records = parity_records(read_both=read_both)
        odd = sum(n for (p, _, _), n in records.items() if p)
        equal = sum(n for (_, a, b), n in records.items() if a == b)
        name = "measure both" if read_both else "parity ancilla"
        print(f"{name:16} odd={odd}/16  final agreement={equal}/16")
