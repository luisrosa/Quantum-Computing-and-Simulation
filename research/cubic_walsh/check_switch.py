"""Finite regression tests for the path construction in path.tex.

Python 3.10+. Only the standard library is needed. Compare end-to-end discovery from ANF coefficients with the hidden layout. Feed the known primitive
projectors through a random dual basis change; compare S1 and the lower-term
clauses to direct layout tests for all 16 assignments. Also runs centroid extraction. No tree-decomposition solver is required.
"""
import random
from itertools import product, combinations
from hidden_layout import layouts, value, tensor, projections, compose, standard, transpose

def parity(x):
    return x.bit_count() % 2

def transform(rows, x):
    return sum(parity(a & x) << j for j, a in enumerate(rows))

def fwht(a):
    p = 1
    while p < len(a):
        for j in range(0, len(a), 2*p):
            for k in range(j, j+p):
                a[k], a[k+p] = a[k]+a[k+p], a[k]-a[k+p]
        p *= 2

def third(f, x, y, z):
    return f[x^y^z]^f[x^y]^f[x^z]^f[y^z]^f[x]^f[y]^f[z]^f[0]

def test(m, v, seed):
    r, k = 2*m+1, 2*m
    n = 2*r+k
    mask = (1 << r)-1
    def hyp(x):
        return parity(x & (x >> 1) & sum(1 << j for j in range(0,k,2)))
    def P(x):
        return (x & 1)*hyp(x >> 1)
    def src(x, swap):
        out = 0
        for j in range(m):
            a = (x >> (2*j)) & 7
            out |= int(a & 3 == 3) << (2*j + swap)
            out |= int(a & 6 == 4) << (2*j + 1 - swap)
        return out
    def phase(x, right):
        a, b, h = x & mask, x >> r & mask, x >> (2*r)
        if right:
            a,b = b,a
        return (P(a ^ (v if right else 0)) ^ (P(v) if right else 0)
                ^ parity(a & b) ^ parity(v & b) ^ hyp(h)
                ^ parity(h & src(b,right)))
    rng = random.Random(seed)
    X,Y = [[1 << j for j in range(n)] for _ in range(2)]
    for _ in range(8*n):
        i,j = rng.sample(range(n),2)
        X[i] ^= X[j]
        Y[j] ^= Y[i]
    assert all(parity(x & y)==(i==j) for i,x in enumerate(X) for j,y in enumerate(Y))
    f,g = [[phase(transform(rows,x),right) for x in range(1 << n)]
           for right,rows in enumerate((Y,X))]
    a,b = [[(-1)**q for q in table] for table in (f,g)]
    fwht(a)
    numerator = sum(x*y for x,y in zip(a,b))
    w = [(-1)**P(x) for x in range(1 << r)]
    fwht(w)
    collision = sum(w[z]**2 * sum(src(b,False)==src(b^z,False) for b in range(1 << r))
                    for z in range(1 << r))
    assert numerator == (-1)**P(v) * collision * (1 << (3*n//2-3*r))
    assert 3*(1 << (3*n//2)) <= 8*abs(numerator) < 8*(1 << (3*n//2))
    from fractions import Fraction as Fr
    states=list(product([0,1], repeat=2))
    prob=[Fr(1,4)]*4
    for _ in range(m):
        prob=[sum(prob[i]*Fr((a==aa)+(b==bb)+(a==bb==0)+(aa==b==0),16)
                  for i,(a,aa) in enumerate(states)) for b,bb in states]
    assert sum(prob)<=Fr(5,8)**m
    assert Fr(abs(numerator),1<<(3*n//2))==Fr(3,8)+Fr(1,4*(1<<m))+sum(prob)/2
    I = range(n)
    A = [int(j>=r) for j in I]
    B = [int(not r<=j<2*r) for j in I]
    # Cell membership is known in this regression fixture, independent of
    # dual scrambling. Long, path are primitive indices 0,1 respectively.
    def data(table, cols):
        triples = [t for t in combinations(I,3) if third(table,*(cols[j] for j in t))]
        pairs = [(i,j) for i,j in combinations(I,2) if
                 table[cols[i]^cols[j]]^table[cols[i]]^table[cols[j]]^table[0]]
        return triples,pairs
    left,right = data(f,X), data(g,Y)
    def constraints(data, E,D,p,q):
        triples,pairs = data
        for i,j,l in triples:
            assert E[i]==E[j]==E[l]
            if 2*p[E[i]]+q[D[i]]+q[D[j]]+q[D[l]] != 2:
                return False
        for i,j in pairs:
            for x,y in ((i,j),(j,i)):
                if p[E[x]] and not (p[E[y]] or q[D[y]]):
                    return False
        return True
    def direct(data,groups):
        triples,pairs = data
        return (all(sorted(groups[j] for j in t) in ([0,0,0],[1,1,2]) for t in triples)
                and all({groups[x],groups[y]}!={0,2} for x,y in pairs))
    passed = []
    for bits in product((0,1), repeat=4):
        p,q = bits[:2],bits[2:]
        if any(p[A[j]] and q[B[j]] for j in I):
            continue
        groups = [0 if p[A[j]] else 1 if q[B[j]] else 2 for j in I]
        other = [1-j if j<2 else 2 for j in groups]
        ok = constraints(left,A,B,p,q) and constraints(right,B,A,q,p)
        assert ok == (direct(left,groups) and direct(right,other))
        if ok:
            passed.append(bits)
    assert passed == [(1,0,1,0)]
    U = set(range(1,r)) | set(range(r,2*r,2))
    W = set(range(1,n)) - U
    for side, selected in ((left,U),(right,W)):
        assert all(0 in t or len(selected.intersection(t))<2 for t in side[0])
    # Recover the polynomials in the scrambled basis without any known columns.
    def coefficients(table):
        out={0} if table[0] else set()
        for degree in (1,2,3):
            for support in combinations(range(n),degree):
                x=sum(1<<i for i in support)
                if table[x]^value(out,x):out.add(x)
        return out
    sols=list(layouts(n,coefficients(f),coefficients(g)))
    assert len(sols)==1
    sol=sols[0]
    assert sol['widths']==(r,r,k) and sol['nullity']==1 and sol['blocks']==(2,2)
    U1,V1=sol['left'],sol['right']
    assert all(parity(x&y)==(i==j) for i,x in enumerate(U1) for j,y in enumerate(V1))
    groups=[0]*r+[1]*r+[2]*k
    assert direct(data(f,U1),groups)
    assert direct(data(g,V1),[1]*r+[0]*r+[2]*k)
    print(f"m={m}, v={v}, seed={seed}, overlap={numerator/(1 << (3*n//2))}, valid={passed}")

def check_nullity():
    from fractions import Fraction as F
    C=[[2,0,0,3],[0,2,2,1],[0,3,2,0],[2,1,0,2]]
    assert all(sum(r)*F(2,5)==2 for r in C)
    assert all(sum(x*y for x,y in zip(r,(-3,2,-3,2)))==0 for r in C)
    import itertools
    # The first three rows and columns have a nonzero determinant.
    assert sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) *
               C[0][p[0]]*C[1][p[1]]*C[2][p[2]] for p in itertools.permutations(range(3))) != 0
    assert [x for x in product((0,1),repeat=4) if all(sum(a*b for a,b in zip(r,x))==2 for r in C)]==[(1,0,1,0)]
    print('Path system: rank 3, rational nullity 1, unique Boolean solution')
def edge_cases():
    # A volume form on all three coordinates cannot support both sides.
    assert not list(layouts(3,{7},{7}))
    try:
        list(layouts(4,{7},{7}))
        raise AssertionError("missed radical")
    except ValueError as e:
        assert 'nonzero radical' in str(e)
    # Two disjoint volume forms in dimension six for each side.
    # A nontrivial shear makes the two families of projections noncommuting.
    f={7,56}
    g={7,14,56}
    A=projections(tensor(6,f))
    B=[transpose(x) for x in projections(tensor(6,g))]
    assert any(compose(u,v)!=compose(v,u) for u,v in product(A,B))
    assert not list(layouts(6,f,g))
    print("Negative cases with/without radicals and noncommuting projections passed")

def incidence_regression():
    """Independent assignment enumeration on cubic bipartite incidence graphs.
    Each triple defines a primitive volume. Each side partitions the same
    3*l coordinate positions. Check with and without forbidden quadratic terms.
    """
    rng=random.Random(244128)
    totals=[0,0]
    for l in [2,3,4,5]:
        n=l*3
        for case in range(20):
            A=[i//3 for i in range(n)]
            B=A.copy()
            rng.shuffle(B)
            f={sum(1<<i for i in range(n) if A[i]==j) for j in range(l)}
            g={sum(1<<i for i in range(n) if B[i]==j) for j in range(l)}
            for _ in range(case%5):
                for poly in (f,g):poly.add(sum(1<<i for i in rng.sample(range(n),2)))
            def direct(poly,types):
                for mask in poly:
                    t=sorted(types[j] for j in range(n) if mask>>j&1)
                    if len(t)==3 and t not in ([0,0,0],[1,1,2]):return False
                    if t==[0,2]:return False
                return True
            expected=set()
            for p in product([0,1],repeat=2*l):
                if any(p[a] and p[l+b] for a,b in zip(A,B)):continue
                t=tuple(0 if p[a] else 1 if p[l+b] else 2 for a,b in zip(A,B))
                if direct(f,t) and direct(g,[1-i if i!=2 else 2 for i in t]):
                    expected.add(t)
            actual=set()
            for sol in layouts(n,f,g):
                a,b,_=sol['widths']
                types=[None]*n
                for i,v in enumerate(sol['left']):
                    assert v.bit_count()==1
                    types[v.bit_length()-1]=0 if i<a else 1 if i<a+b else 2
                actual.add(tuple(types))
            assert actual==expected
            totals[bool(actual)]+=1
    print("80 incidence fixtures: infeasible and feasible counts",totals)

if __name__ == "__main__":
    incidence_regression()
    edge_cases()
    check_nullity()
    for m,v,seed in product((1,2),(0,7),(101,202)):
        test(m,v,seed)
