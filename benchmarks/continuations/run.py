"""Matched continuations on a family with two disjoint affine cells.

Run at the repository root. The correctness checks use only exact arithmetic.
Reported times and peak Python allocations are local measurements. They never
affect acceptance. The output is isolated unless --refresh is specified.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns
import argparse
import json
import platform
import sys
import tracemalloc

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "examples"), str(ROOT / "code/controlled_contraction")]
from coarse_computer import Tickets, tapes
from controlled_cubic import Affine
from controlled_collective import approximate_train
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum
from controlled_layered import affine_solution
from controlled_output_law import compile_fiber_law
from controlled_rerepresentation import WorkCapExceeded


def graph_input(m, phase_bit=0):
    """H on all, CCZ(0,i,m+i) for 1<=i<=m, H on y. Then optional Z(0)."""
    d, b = m, 2*m + 1
    terms = set()
    gates = [('H', i) for i in range(b)]
    for i in range(1, m+1):
        k = 1 << (i-1)
        terms.update({k | (1 << (d + m + i)), k | ((1 | (1 << i)) << d)})
        gates.append(('CCZ', 0, i, m+i))
    gates.extend(('H', m+i) for i in range(1, m+1))
    if phase_bit:
        terms.add(1 << d)
        gates.append(('Z', 0))
    return (d, b, frozenset(terms)), gates


def endpoint(x, m):
    return x | (((x >> 1) if x & 1 else 0) << (m+1))


def direct(m, event):
    """Sum over fair x assignments after substituting y = x0 * x_tail."""
    return F(sum(all(not eq.value(endpoint(x, m)) for eq in event)
                 for x in range(1 << (m+1))), 1 << (m+1))


def split(m, event):
    """Structure-aware control. Fix x0, then count solutions by elimination."""
    points = 0
    for control in (0, 1):
        rows = tuple(Affine(((eq.mask >> 1) & ((1 << m) - 1)) ^
                            ((eq.mask >> (m+1)) if control else 0),
                            eq.const ^ (control & eq.mask)) for eq in event)
        aff = affine_solution(rows, m)
        if aff is not None:
            points += 1 << len(aff[1])
    return F(points, 1 << (m+1))


def feedback_sample(m, phase_bit, tape):
    """Direct sampler for this family. The tape holds 2 bits at m=1, else m+2."""
    tail = tape & ((1 << m) - 1)
    control = (tape >> m) & 1
    outcome = tail & 1
    if outcome:
        final_control = control
    elif tail:
        final_control = (tape >> (m+1)) & 1
    else:
        final_control = phase_bit
    return outcome, final_control | (tail << 1) | ((tail * control) << (m+1))


def transcript(m, phase_bit):
    """Compare the actual ticket device, the exact signed state and the law.

    Two endings. First just read Z. For feedback measure x1, apply H(0) on
    outcome zero and Z(0) on outcome one. Read all wires in both cases.
    """
    args, gates = graph_input(m, phase_bit)
    _, n, _ = args
    law = compile_fiber_law(*args)
    state = GSum(n, (BoundaryKernel(n, support=tuple(Affine(1 << i) for i in range(n))),))
    for gate in gates:
        state = state.update(gate)
    histogram = Counter(law.sample_minimal_ticket(t)
                        for t in range(1 << law.minimum_random_bits))
    total = 1 << (n+m)
    assert state.mass() == total
    z_law = {z: F(c, 1 << law.minimum_random_bits) for z, c in histogram.items()}
    for z in range(1 << n):
        assert z_law.get(z, 0) == state.value(z)**2 / total
    # Static conditioning and signed parity on the same compiled prefix.
    for a in (0, 1):
        event = (Affine(2, a),)
        mass = law.mass(event)
        assert mass == direct(m, event) == F(1, 2)
        mask = 1 << (m+1)
        expect = sum(p*(-1)**bool(z & mask) for z, p in z_law.items() if z & 2 == a*2)
        assert expect == law.parity_expectation(mask, event)
        assert expect / mass == (1-a)
    assert law.parity_expectation(1 << (m+1)) == F(1, 2)
    feedback = {}
    for a in (0, 1):
        branch = state.slice({1: a}).update(('Z' if a else 'H', 0))
        for z in range(1 << (n-1)):
            original = (z & 1) | (a << 1) | ((z >> 1) << 2)
            if (amp := branch.value(z)):
                feedback[(a, original)] = amp**2 / (total * (1 if a else 2))
    assert sum(feedback.values()) == 1
    bits = 2 if m == 1 else m+2
    samples = Counter(feedback_sample(m, phase_bit, t) for t in range(1 << bits))
    assert {out: F(c, 1 << bits) for out, c in samples.items()} == feedback
    assert max(p.denominator for p in feedback.values()) == 1 << bits
    ordinary, adaptive = Counter(), Counter()
    for tape in tapes(n+m+1):
        machine = Tickets(n, tape)
        for gate in gates:
            machine.step(*gate)
        ordinary[machine.address] += 1
        a = machine.step("MZ", 1)
        machine.step("Z" if a else "H", 0)
        final = sum(machine.step("MZ", i) << i for i in range(n))
        adaptive[a, final] += 1
    for counts, target in ((ordinary, z_law), (adaptive, feedback)):
        assert {out: F(c, 2*total) for out, c in counts.items()} == target
    return z_law, feedback


def check_feedback(m):
    z0, f0 = transcript(m, 0)
    z1, f1 = transcript(m, 1)
    assert z0 == z1 and f0 != f1
    tv = sum(abs(f0.get(j, 0)-f1.get(j, 0)) for j in f0.keys() | f1.keys()) / 2
    assert tv == F(1, 1 << m)
    return dict(m=m, same_terminal_law=True, feedback_tv=str(tv),
                records=[len(f0), len(f1)], tapes_per_prefix=1 << (3*m+2))


def measure(task, repeats):
    times = []
    for _ in range(repeats):
        t = perf_counter_ns()
        result = task()
        times.append(perf_counter_ns()-t)
    # Do not include allocation tracing overhead in elapsed time.
    tracemalloc.start()
    try:
        task()
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    return result, median(times), peak


def query_panel(m, count, repeats):
    args, _ = graph_input(m)
    rng = Random(90210 + m)
    events = [tuple(Affine(rng.randrange(1, 1 << args[1]), rng.randrange(2))
                    for _ in range(1 + i % 4)) for i in range(count)]
    law, setup, peak = measure(lambda: compile_fiber_law(*args), repeats)
    cap_failed = False
    try:
        compile_fiber_law(*args, max_core_defect=m, max_branches=4)
    except WorkCapExceeded:
        cap_failed = True
    results = {}
    reference = None
    for name, fn in (("substitute", lambda e: direct(m, e)),
                     ("known_split", lambda e: split(m, e)), ("compiled", law.mass)):
        vals, elapsed, mem = measure(lambda: [fn(e) for e in events], repeats)
        if reference is None:
            reference = vals
        assert vals == reference
        results[name] = dict(ns_per_query=round(elapsed/count), peak_batch_bytes=mem)
    for name in ("substitute", "known_split"):
        saving = results[name]["ns_per_query"] - results["compiled"]["ns_per_query"]
        results[name]["crossover_queries"] = int(setup // saving + 1) if saving > 0 else None
    assert law.gauss_calls_per_query == 2 and cap_failed
    return dict(m=m, queries=count, setup_ns=setup, setup_peak_bytes=peak,
                fair_bits=law.minimum_random_bits, calls=law.gauss_calls_per_query,
                loose_cap_exhausted=cap_failed, total_mass_across_queries=str(sum(reference)),
                methods=results)


def train_panel(m, spike, repeats, *, matched=True):
    diagonal = BoundaryKernel(2*m, support=tuple(Affine((1 << i) | (1 << (m+i))) for i in range(m)), kappa=F(1, 1 << m))
    origin = BoundaryKernel(2*m, support=tuple(Affine(1 << i) for i in range(2*m)))
    value = GSum(2*m, (origin, diagonal) if spike else (diagonal,))
    tolerance = value.mass() / 8 if matched else F(1, 8)
    out, elapsed, peak = measure(lambda: approximate_train(
        value, tolerance, target_rank=1, max_rank=1 if matched else None), repeats)
    record = dict(m=m, spike=spike, input_norm_squared=str(out["source_squared_norm"]),
                  tolerance=str(tolerance), status=out["status"], elapsed_ns=elapsed,
                  peak_python_bytes=peak, work=out["work"])
    if not spike:
        assert out["status"] == "rank_cap_exhausted"
        return dict(record, failed_cut=out["cut"], cap=1,
                    residual=str(out["cuts"][-1]["error_squared"]))
    tt = out["train"]
    inner = sum(value.value(i)*tt.value(i) for i in (x | (x << m) for x in range(1 << m)))
    true = out["source_squared_norm"] + tt.mass() - 2*inner
    assert true == F((1 << m) - 1, 1 << (2*m)) <= out["error_squared_bound"] <= tolerance
    assert all(c["rank"] == 1 for c in out["cuts"])
    return dict(record, actual=str(true), bound=str(out["error_squared_bound"]),
                bonds=len(out["cuts"]), cap=out["rank_cap"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true")
    parser.add_argument("--check", action="store_true", help="only run exact transcript tests")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Enable assertions")
    checks = [check_feedback(m) for m in (1, 2, 3)]
    if args.check:
        print("Complete joint laws agree across signed, ticket and direct implementations.", checks)
    else:
        data = dict(python=platform.python_version(), system=platform.system(),
                    machine=platform.machine(), feedback=checks, repeats=3,
                    queries=[query_panel(m, 48, 3) for m in (4, 8, 12)],
                    trains=[train_panel(8, True, 3, matched=False)] +
                           [train_panel(8, s, 3) for s in (True, False)])
        dest = Path(__file__).parent if args.refresh else ROOT / "build/benchmarks/continuations"
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "results.json").write_text(json.dumps(data, indent=2) + "\n")
        print(dest / "results.json")
