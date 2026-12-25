"""Compare M7's reduction directly with efficient edge domination, no graph library."""
from itertools import combinations
from random import Random
from hidden_layout import layouts

def encoding(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) == 3 for a in adj)
    bit = {arc: 1 << j for j, arc in enumerate(sorted(
        (u, v) for u in range(n) for v in adj[u]))}
    f = {sum(bit[u, v] for v in adj[u]) for u in range(n)}
    g = {sum(bit[v, u] for v in adj[u]) for u in range(n)}
    f |= {bit[u, v] | bit[v, u] for u, v in edges}
    return bit, f, g

def independent(n, edges):
    # An edge in an efficient dominating set covers itself and four others.
    if len(edges) % 5:
        return set()
    cover = [{i for i, e in enumerate(edges) if set(e).intersection(edge)}
             for edge in edges]
    answers = set()
    for chosen in combinations(range(len(edges)), len(edges) // 5):
        if len(set().union(*(cover[i] for i in chosen))) == len(edges):
            endpoints = {x for i in chosen for x in edges[i]}
            answers.add(frozenset(range(n)) - endpoints)
    return answers

def check(n, edges):
    edges = sorted(edges)
    bit, f, g = encoding(n, edges)
    expected = independent(n, edges)
    recovered = []
    for sol in layouts(3*n, f, g):
        a, b, h = sol["widths"]
        left = sum(sol["left"][:a])
        right = sum(sol["right"][a:a+b])
        selected = frozenset(u for (u,v), w in bit.items() if left & w)
        assert left == sum(w for (u,v), w in bit.items() if u in selected)
        assert right == sum(w for (u,v), w in bit.items() if v in selected)
        assert a == b == 3 * len(selected)
        assert h == 3*n - a - b
        recovered.append(selected)
    assert len(recovered) == len(expected) and set(recovered) == expected
    return len(expected)

def cubic(n, rng):
    for _ in range(5000):
        stubs = list(range(n)) * 3
        rng.shuffle(stubs)
        edges = {tuple(sorted(e)) for e in zip(stubs[::2], stubs[1::2])}
        if 2*len(edges) == 3*n and all(u != v for u, v in edges):
            return edges
    raise RuntimeError("Failed to generate a cubic graph")

def main():
    # A direct calculation of the normalized l1 norm for a single triple.
    values = [sum((-1)**((x == 7) + (x & y).bit_count()) for x in range(8))
              for y in range(8)]
    assert sum(map(abs, values)) == 20
    assert 9 * 25**10 < 32**10
    petersen = {(u, j) for j, pair in enumerate(combinations(range(4), 2), 4)
                for u in pair} | {(4,9), (5,8), (6,7)}
    assert check(10, petersen) == 5
    assert check(4, set(combinations(range(4), 2))) == 0
    rng = Random(20261221)
    counts = [check(n, cubic(n,rng)) for n in (6,8,10,12) for _ in range(10)]
    print("Graph reduction: K4 has 0 and Petersen has 5 layouts.")
    print("40 seeded graphs matched direct edge enumeration. Feasible:", sum(bool(x) for x in counts))
    print("Triple Walsh l1 = 5/2. The yes-instance upper bound is below 1/3.")

if __name__ == "__main__":
    main()
