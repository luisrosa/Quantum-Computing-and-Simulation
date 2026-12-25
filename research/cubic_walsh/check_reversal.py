"""An exact witness for the reversal terms in M7. Python 3.10+, standard library."""
from itertools import combinations
from sys import argv

perm = (0, 1, 3, 2, 5, 4)
edges = set()
def add(u, v):
    assert u != v
    edges.add(tuple(sorted((u, v))))

for i in range(6):
    for start in (0, 6):
        add(start + i, start + (i + 1) % 6)
    add(12+i, i)
    add(12+i, 6+perm[i])
    add(12+i, 18+i//3)

V = range(20)
adj = [{u ^ v ^ x for u, v in edges if x in (u,v)} for x in V]
assert len(edges) == 30 and all(len(a) == 3 for a in adj)
p = [1]*6 + [0]*12 + [1]*2
q = [0]*6 + [1]*6 + [0]*6 + [1]*2
def lhs(r, s):
    return [2*r[x] + sum(s[y] for y in adj[x]) for x in V]
assert lhs(p, q) == lhs(q, p) == [2]*20
assert all(not (p[x] and q[y]) for x in V for y in adj[x])
assert 12 in adj[0] and p[0] == 1 and p[12] == q[0] == 0
w = [2,1,0,-1,3,-3, 2,-2,2,-1,0,0, -2,0,0,-1,-2,1, 1,1]
assert sum(w) == 1
assert lhs(w,w) == [4*(x == 1) + (x == 12) for x in V]
assert all(4*x+y != 2 for x in (0,1) for y in (0,1))
print('Both relaxed rows hold. The edge 0 -> 12 breaks Link.')
print('Exact certificate forces 4*z[1] + z[12] = 2, impossible for bits.')

# Independent test using the definition of efficient edge domination.
# A selected edge covers exactly five edges. Six must cover all thirty.
edges = sorted(edges)
covers = [sum(1<<j for j,f in enumerate(edges) if set(e).intersection(f))
          for e in edges]
assert all(c.bit_count() == 5 for c in covers)
assert not any((a|b|c|d|e|f) == (1<<30)-1
               for a,b,c,d,e,f in combinations(covers,6))
print('No efficient edge domination among all 593775 six-edge sets.')

# Optional test using the paired layout solver in this directory.
if '--repo' in argv:
    from check_hardness import encoding
    from hidden_layout import layouts
    _, left, right = encoding(20, edges)
    pure = {x for x in left if x.bit_count() == 3}
    counts = [sum(1 for _ in layouts(60, f, right)) for f in (pure, left)]
    assert counts == [2, 0]
    print('Layout counts without and with the reversal terms:', counts)
