"""The two rows of the simple continuation experiment, using the repo's gates.

Compute the exact probability matrix after a final H, its determinant,
and the maximum TV error if the predictor uses the midpoint for both rows.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, str(Path('benchmarks/continuations').resolve()))
from interfaces import graph_input, prepare, dense_step

def compare(m):
    rows, static = [], []
    for phase in (0,1):
        args,gates = graph_input(m,phase)
        state = prepare(args[1],gates,True)
        static.append([a*a for a in state])
        final = dense_step(state,('H',0))
        counts = [sum(a*a for a in final[z::2]) for z in (0,1)]
        rows.append([F(a,sum(counts)) for a in counts])
    assert static[0]==static[1]
    u,v=rows
    det=u[0]*v[1]-u[1]*v[0]
    tv=sum(abs(x-y) for x,y in zip(u,v))/2
    mid=[(x+y)/2 for x,y in zip(u,v)]
    loss=max(sum(abs(x-y) for x,y in zip(w,mid))/2 for w in rows)
    assert det==tv==F(1,2**m) and loss==tv/2
    print(f'wires={2*m+1}  Pr(0)={u[0]}, {v[0]}  det=TV={tv}  common midpoint loss={loss}')

if __name__=='__main__':
    for m in range(1,8):
        compare(m)
