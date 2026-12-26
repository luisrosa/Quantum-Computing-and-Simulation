"""Compare three descriptions of a common prefix on identical follow-up requests.

The dense baseline starts from the gates. The output law starts from the
graph phase in history coordinates. The signed expansion starts from gates.
Costs for conditioning include both joint and marginal mass calculations.
"""
from fractions import Fraction as F
from random import Random
from pathlib import Path
import argparse
import json
import platform

from run import (Affine, BoundaryKernel, GSum, ROOT, compile_fiber_law,
                 graph_input, measure)
from controlled_rerepresentation import gaussian_sum_mass


def dense_step(vec, gate):
    kind, *wires = gate
    if kind in ("CCZ", "Z"):
        mask = sum(1 << j for j in wires)
        return tuple(-v if i & mask == mask else v for i, v in enumerate(vec))
    assert kind == "H"
    mask = 1 << wires[0]
    return tuple(vec[i & ~mask] + (-1 if i & mask else 1)*vec[i | mask]
                 for i in range(len(vec)))


def prepare(n, gates, dense):
    if dense:
        state = (1,) + (0,)*((1 << n)-1)
    else:
        atom = BoundaryKernel(n, support=tuple(Affine(1 << i) for i in range(n)))
        state = GSum(n, (atom,))
    for gate in gates:
        state = dense_step(state, gate) if dense else state.update(gate)
    return state


def requests(m, phase, trials):
    args, gates = graph_input(m, phase)
    n = args[1]
    norm = 1 << (n + m)
    rng = Random(1938+m)
    # Each condition fixes one freely varying x bit. Marginals are 1/2.
    queries = [((Affine(1 << (1+j % m), (j//m) % 2),),
                tuple(Affine(rng.randrange(1, 1 << n), rng.getrandbits(1))
                      for _ in range(1 + j % 3))) for j in range(12)]
    record = dict(m=m, phase=phase, methods={})
    baseline = None
    for method in ("dense", "probability", "signed"):
        dense = method == "dense"
        static = method == "probability"
        def setup():
            if static:
                return compile_fiber_law(*args)
            return prepare(n, gates, dense)

        state, cost, peak = measure(setup, trials)
        row = dict(setup_ns=cost, setup_peak_bytes=peak)
        if static:
            row.update(fair_bits=state.minimum_random_bits,
                       probes=sum(s.core.searched_forms for s in state.slices))
        if method == "signed":
            row["terms"] = len(state.terms)

        def mass(event):
            if static:
                return state.mass(event)
            if dense:
                return F(sum(v*v for x, v in enumerate(state)
                             if all(not r.value(x) for r in event)), norm)
            return gaussian_sum_mass(state.terms, equations=event)/norm

        def conditioned():
            return [mass(given + event)/mass(given) for given, event in queries]

        assert mass(()) == 1
        parity = lambda: 2*mass((Affine(1 << (m+1)),)) - 1
        p, elapsed, mem = measure(parity, trials)
        assert p == F(1, 2)
        row.update(parity_ns=elapsed, parity_peak_bytes=mem)
        values, elapsed, mem = measure(conditioned, trials)
        if baseline is None:
            baseline = values
        assert values == baseline
        row.update(conditional_batch_ns=elapsed, conditional_peak_bytes=mem)
        if not static:
            def interfere():
                if dense:
                    after = dense_step(state, ("H", 0))
                    return F(sum((-1 if x & 1 else 1)*a*a
                                 for x, a in enumerate(after)), 2*norm)
                return state.update(("H", 0)).parity(1)/(2*norm)
            result, elapsed, mem = measure(interfere, trials)
            assert result == F((-1)**phase, 1 << m)
            row.update(coherent_parity=str(result), coherent_ns=elapsed,
                       coherent_peak_bytes=mem)
        else:
            row["coherent_parity"] = None
        record["methods"][method] = row
    record["conditional"] = list(map(str, baseline))
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true")
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    if not __debug__:
        raise SystemExit("Enable assertions")
    repeats = 1 if opts.check else 3
    rows = []
    for size in (1, 2, 3, 4):
        a, b = (requests(size, phase, repeats) for phase in (0, 1))
        assert a["conditional"] == b["conditional"]
        rows.extend((a, b))
    if opts.check:
        values = [row["methods"]["signed"]["coherent_parity"] for row in (a, b)]
        print(f"{2*size+1} wires. All {1+len(a['conditional'])} static answers agree. "
              f"After H the two parities are {values[0]} and {values[1]}.")
    else:
        out = Path(__file__).parent if opts.refresh else ROOT / "build/benchmarks/continuations"
        out.mkdir(parents=True, exist_ok=True)
        data = dict(python=platform.python_version(), machine=platform.machine(),
                    system=platform.system(), repeats=repeats, trials=rows)
        (out / "interfaces.json").write_text(json.dumps(data, indent=2) + "\n")
        print(out / "interfaces.json")
