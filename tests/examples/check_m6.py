"""Check the exact shortcut on a scrambled triangle at r = 22.

Compare with the cost of enumerating all small-bias directions. The graph
is used only to generate the input and independently verify its answer.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from random import Random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path('research/cubic_walsh').resolve()))
from check_readout import mask, shear
from one_sided_readout import readout, estimate, _use_table

m, r, n = 3, 22, 45
eta = F(1, 2000)
# K3. The four independent sets give a bias of (3/8)^3 * 4/8.
edges = [(0,1),(0,2),(1,2)]
phase = {mask(*t) for v in range(m) for t in combinations(range(5*v,5*v+5),3)}
phase |= {mask(15+u,15+v,18+j) for j,(u,v) in enumerate(edges)}
phase |= {mask(j,r+j) for j in range(r)}
phase |= {mask(2*r,r+j,r+j+1) for j in range(0,r,2)}
phase |= {mask(r),mask(r+1),mask(r+2)}
rng = Random(20261226)
for _ in range(3*n):
    phase = shear(phase, *rng.sample(range(n),2))
out = readout(n, phase, 0)
assert out.sign == -1 and len(out.long_space)==r
assert F(3,8)**(4*m) > 8*eta**2 and r>20
q = 2
while q <= (r-1)/eta:
    q *= 2
assert q==65536
assert not _use_table(r, F(1, 4))
assert not _use_table(25, F(1, 10**9))
assert _use_table(24, F(1, 10**9))
answer, method = estimate(n, phase, 0, eta)
bias = F(3, 8)**m * F(4, 8)
assert bias == F(27, 1024)
assert method == "exact" and answer == -(1 + bias**2)/4
print("Recovered sign:", out.sign, "Exact bias:", bias)
print("Quadratic sums avoided:", q*q)
print("Exact table bytes:", 1 << r, "Subset updates:", r*(1 << (r-1)))
