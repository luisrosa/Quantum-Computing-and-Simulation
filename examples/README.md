# Two classical machines

[Why these examples](../MOTIVATION.md) · [Implementation](coarse_computer.py) · [Tests](test_coarse_computer.py) · [Papers](../papers/README.md)

From the repository root, run the following with Python 3.10 or later. Both scripts use the standard library.

```sh
python3 examples/coarse_computer.py
python3 examples/test_coarse_computer.py
```

We enumerate every random tape. Each count below is exact.

## Can a later gate recover an invisible distinction?

`Pairs` stores four bits. The two pair parities encode a state prepared in the $Z$ or $X$ basis. We start at zero, apply $H$, optionally flip the phase, then apply $H$ again and measure in the $Z$ basis. In a second run we insert a $Z$ measurement immediately before the last $H$.

| Phase flip | Intermediate measurement | Final ones | Probability |
|---|---|---:|---:|
| Off | Absent | 0 of 16 | 0 |
| On | Absent | 16 of 16 | 1 |
| Off | Present | 16 of 32 | 1/2 |
| On | Present | 16 of 32 | 1/2 |

Three bits initialize the device, including the two masks. Each measurement uses another bit to randomize the other parity. The extra measurement doubles the number of tapes. Ignoring its report still changes the final distribution.

## Can we make the address itself have the right probability?

Apply $H$ to each of three wires, apply $CCZ$ and repeat the Hadamards. The sign flips only at $111$ in the middle. Each of the six Hadamards consumes one fair bit. We compare two implementations on the same collection of 64 tapes.

| Address | Arrivals in `signed_path` | Signed sum | Reports from `Tickets` |
|---|---:|---:|---:|
| 000 | 8 | 6 | 36 |
| 001, 010, 100, 111 | 8 each | 2 each | 4 each |
| 011, 101, 110 | 8 each | −2 each | 4 each |

A signed path carries a sign and an address. Simply reporting the address gives the first column. The second column requires summing contributions from different runs. The ticket machine instead updates a full array of signed numerators, then moves one ticket between partner addresses at each Hadamard. It can report its current address directly. Its output counts equal the squares of the signed sums. The [derivation](../MOTIVATION.md) explains why.

## What does the parity detector leave behind?

On two wires in $|++\rangle$, run `parity_records` with a zero ancilla to collect the parity, then repeat with individual measurements that reveal only their parity to the controller. Apply $H$ on each original wire and read both. All four Hadamards use fair bits. The detector implementation is fixed for the whole run.

| First measurement | Odd reports | Final bits agree | Full records |
|---|---:|---:|---|
| Parity ancilla | 8 of 16 | 16 of 16 | Each $(p,x,x)$ occurs four times |
| Individual bits | 8 of 16 | 8 of 16 | Each $(p,x,y)$ occurs twice |

Here $p$ is the public parity and $x,y$ are the final bits. The tests compare each record on all tapes. The [calculation](../MOTIVATION.md#the-same-parity-can-leave-two-different-states) explains the difference.

## Who can see what?

`run` advances the program by one instruction at a time. An instruction can be a function of the report tuple. For example, run the following from the `examples` directory to prepare a correlated pair, read one wire, then use that report to reset the other.

```python
from coarse_computer import Tickets, run, tapes

program = [
    ("H", 0), ("CX", 0, 1), ("MZ", 0),
    lambda report: ("X", 1) if report[0] else ("Z", 1),
    ("MZ", 1),
]
print([run(Tickets(2, tape), program) for tape in tapes(1)])
# [(0, 0), (1, 0)]
```

The controller sees the reports. The test harness can also inspect the implementation to check how it works. The interface models allowed operations, with no attempt to sandbox arbitrary Python. A logical tick can take exponential work in `Tickets`. The script limits this dense example to 12 wires.

The tests compare the four preparation distributions after every supported operation, check feedback on both machines and check every ticket after every prefix of the three-wire circuit. The last test branches on a measurement with probabilities $3/4$ and $1/4$, chooses the next gate from that report and verifies the joint distribution of all three reports.
