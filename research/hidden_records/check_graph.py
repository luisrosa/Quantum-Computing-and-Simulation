"""Check the graph reduction with exact gate amplitudes and the M4 compiler."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code" / "controlled_contraction"))
from controlled_output_law import compile_fiber_law
from record_test import test_record


def span(rows):
    points = {0}
    for row in rows:
        points |= {x ^ row for x in points}
    return frozenset(points)


def spaces(n):
    """All binary subspaces with one basis per space."""
    todo = [()]
    seen = {span(())}
    while todo:
        rows = todo.pop()
        yield rows
        for a in range(1, 1 << n):
            u = span((*rows, a))
            if u not in seen:
                seen.add(u)
                todo.append((*rows, a))


def prefix(n, edges):
    """Wire order is b, selector t (little endian), data, clean scratch."""
    r = (max(1, len(edges)) - 1).bit_length()
    x = list(range(1 + r, 1 + r + n))
    work = list(range(1 + r + n, 1 + 2*r + n))
    gates = [('H', i) for i in range(1 + r)]

    def paired():
        gates.extend(('H', i) for i in x)
        gates.append(('tap', *x))
        gates.extend(('H', i) for i in x)

    paired()
    for label, (i, j) in enumerate(edges):
        chain = []
        prev = x[i]
        for k, target in enumerate(work):
            chain.append(('H', target))
            if not (label >> k) & 1:
                chain.append(('CZ', prev, target))
            chain.extend([('CCZ', 1+k, prev, target), ('H', target)])
            prev = target
        gates.extend(chain)
        gates.append(('CCZ', 0, prev, x[j]))
        gates.extend(reversed(chain))
    paired()
    return 1 + 2*r + n, r, gates


def gate_test(n, edges, rows):
    """An explicit coherent XOR record. No random twists in this calculation."""
    width, r, gates = prefix(n, edges)
    state = {0: 1}
    scale = 1
    for op, *wires in gates + [('read',), ('H', 0)]:
        if op == 'read':
            mass = defaultdict(int)
            for k, v in state.items():
                mass[k % (1 << width)] += v*v
            assert mass == {i: scale >> (1+r) for i in range(2 << r)}
        elif op == 'tap':
            out = {}
            for k, v in state.items():
                data = (k >> (1+r)) % (1 << n)
                tag = sum(((data & row).bit_count() % 2) << i
                          for i, row in enumerate(rows))
                out[k ^ (tag << width)] = v
            state = out
        elif op == 'H':
            t = 1 << wires[0]
            out = defaultdict(int)
            for k, v in state.items():
                out[k & ~t] += v
                out[k | t] += -v if k & t else v
            state = {k: v for k, v in out.items() if v}
            scale *= 2
        else:
            mask = sum(1 << i for i in wires)
            state = {k: -v if k & mask == mask else v for k, v in state.items()}
    assert sum(v*v for v in state.values()) == scale
    gap = Fraction(sum(v*v for k, v in state.items() if k & 1), scale)
    u = span(rows)
    prediction = Fraction(sum((a >> i) & (a >> j) & 1
                              for a in u for i, j in edges), len(u) << r)
    assert gap == prediction
    support = 0
    for row in rows:
        support |= row
    affected = any((support >> i) & (support >> j) & 1 for i, j in edges)
    assert bool(gap) == affected
    assert not gap or gap >= Fraction(1, 4 << r)
    if not gap:
        # In the safe case the system and the record return to a product.
        assert len(state) == 1 << r and len(set(state.values())) == 1
        assert set(state) == {2*i for i in range(1 << r)}
    return gap


def compile_test(n, edges):
    """Extract the uninstrumented prefix from gates and pass it to M4."""
    width, r, gates = prefix(n, edges)
    current = [None] * width
    taps = []
    terms = set()
    total = 0
    for op, *wires in gates:
        if op == 'tap':
            taps.append(tuple(current[i] for i in wires))
            continue
        if op == 'H':
            wire = wires[0]
            inputs = (current[wire], total)
            current[wire] = total
            total += 1
        else:
            inputs = tuple(current[i] for i in wires)
        if None not in inputs:
            terms.symmetric_difference_update([tuple(sorted(inputs))])
    assert None not in current
    d = total - width
    order = sorted(set(range(total)) - set(current)) + current
    ids = {v: i for i, v in enumerate(order)}
    phase = frozenset(sum(1 << ids[i] for i in t) for t in terms)
    assert all(m.bit_count() <= 3 and (m % (1 << d)).bit_count() <= 2
               for m in phase)
    law = compile_fiber_law(d, width, phase, max_core_defect=0, max_pencil_slices=2 << r)
    assert law.normalized and len(law.pencil_rows) <= r + 1
    assert law.minimum_random_bits == r+1
    assert {law.sample_minimal_ticket(i) for i in range(2 << r)} == set(range(2 << r))
    menu = [(1 << ids[p]) | (1 << ids[q]) for p, q in zip(*taps)]
    assert all(row.bit_length() <= d for row in menu)
    return law, menu


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = 0
    sizes = []
    for n in (1, 2, 3):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
            law, menu = compile_test(n, edges)
            sizes.append((law.hidden_bits, len(law.pencil_rows)))
            best = 0
            for rows in spaces(n):
                gap = gate_test(n, edges, rows)
                recorded = [sum(menu[i] for i in range(n) if row >> i & 1) for row in rows]
                outcome = test_record(law, recorded, assume_balanced=True)
                assert outcome.terminal_tv == 0 and outcome.unchanged_state == (gap == 0)
                if not gap:
                    best = max(best, len(rows))
                count += 1
            alpha = max(a.bit_count() for a in range(1 << n)
                        if not any((a >> i) & (a >> j) & 1 for i, j in edges))
            assert best == alpha
    print(f'{len(sizes)} labelled graphs, {count} graph/subspace pairs checked at gate level.')
    print('Single edge, tap 1, tap 2, both, XOR, respectively:',
          *(gate_test(2, [(0, 1)], rows) for rows in [(1,), (2,), (1, 2), (3,)]))
    for edges in ([(0, 1), (1, 2), (2, 3)], list(combinations(range(4), 2))):
        law, menu = compile_test(4, edges)
        assert not test_record(law, menu, assume_balanced=True).unchanged_state
        sizes.append((law.hidden_bits, len(law.pencil_rows)))
    print(f'M4 compiled {len(sizes)} prefixes at defect cap zero. Maximum (hidden bits, pencil rank) = {max(sizes)}.')
    check_constant_gap()


def check_constant_gap():
    """Every nonzero edge word has parity 1 on at least a quarter of the addresses."""
    trials = 0
    for m in range(1, 9):
        # Polynomial bases modulo x, x^2+x+1, x^3+x+1, x^4+x+1.
        r = (2*m - 1).bit_length()
        q = 1 << r
        modulus = (0, 2, 7, 11, 19)[r]

        def multiply(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                x <<= 1
                if x >= q:
                    x ^= modulus
                y >>= 1
            return z

        masks = []
        for u in range(q):
            assert len({multiply(u, v) for v in range(q)}) == (q if u else 1)
            powers = [1]
            for _ in range(1, m):
                powers.append(multiply(powers[-1], u))
            for v in range(q):
                masks.append(sum(((v & x).bit_count() % 2) << j for j, x in enumerate(powers)))
        for word in range(1, 1 << m):
            success = sum((word & mask).bit_count() % 2 for mask in masks)
            assert 4 * success >= len(masks)
            trials += 1
    print(f'All {trials} nonzero edge words through eight edges crossed the 1/4 parity bound.')


if __name__ == '__main__':
    main()
