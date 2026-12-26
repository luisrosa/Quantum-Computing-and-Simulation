"""Finite checks for the additive Gaussian + tensor-train obstruction.
Standard library + NumPy. Exact sparse elimination uses fractions.
"""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
from math import comb
import numpy as np

rng = Random(31212)
def matrix(n, m):
    return np.array([[F(rng.randint(-4,4)) for j in range(m)] for i in range(n)],dtype=object).reshape(n,m)

def solve(M,y):
    # Return one exact solution, or None if inconsistent.
    a=np.column_stack([M,y]).copy()
    m,n=M.shape
    piv=[]
    for c in range(n):
        r=len(piv)
        i=next((i for i in range(r,m) if a[i,c]),None)
        if i is None: continue
        a[[i,r]]=a[[r,i]]
        a[r]=a[r]/a[r,c]
        for j in range(m):
            if j!=r: a[j]-=a[j,c]*a[r]
        piv.append(c)
    if any(a[len(piv):,-1]):return None
    out=np.full(n,F(0),dtype=object)
    out[piv]=a[:len(piv),-1]
    assert (M@out==y).all()
    return out

def cancellation():
    rows=0
    for D in range(5):
        for case in range(15):
            V=matrix(D,7)
            W=matrix(4,7)
            if case%4==0 and D: V[-1]=V[0]
            # Large terms with opposite signs, plus an exactly known residual.
            T=(10**20*matrix(12,D)@V).reshape(3,4,7) if D else np.full((3,4,7),F(0))
            c=matrix(3,1).ravel()
            R=matrix(12,7).reshape(3,4,7)
            G=c[:,None,None]*W-T-R
            for i,w in enumerate(W):
                coeff=solve(V@V.T,V@w) if D else []
                u=w-V.T@coeff if D else w
                sq=u@u
                if not sq:continue
                cost=sum(a*a for a in R[:,i,:].flat)
                cols=np.vstack([V,w])
                y=np.array([F(0)]*D+[F(1)])
                # Exhaustive choice of sparse support on small cases. The theorem
                # upper bounds the squared vector error, not the coefficient norm.
                for S in combinations(range(7),D+1):
                    z=solve(cols[:,S],y)
                    if z is None:continue
                    assert not any(T[:,i,:][:,S]@z)
                    d=c-G[:,i,:][:,S]@z
                    if (d@d)*sq<=cost:break
                else:raise AssertionError('no sparse cancellation')
                rows+=1
    print('Sparse cancellation: exact rational row checks',rows)

def brank(rows):
    b={}
    for x in rows:
        while x:
            h=x.bit_length()
            if h not in b:
                b[h]=x
                break
            x^=b[h]
    return len(b)

def graph_check():
    # Exhaust all subgraphs and nontrivial cuts of a five-cycle.
    m=5
    E=[(i,(i+1)%m) for i in range(m)]
    patterns=np.arange(1<<m)
    checks=0
    for L in range(1,(1<<m)-1):
        l=[v for v in range(m) if L>>v&1]
        r=[v for v in range(m) if v not in l]
        cross=[(u,v) if u in l else (v,u) for u,v in E if (u in l)!=(v in l)]
        p=max(len(S) for k in range(len(cross)+1) for S in combinations(cross,k)
            if all((u,b) not in cross and (a,v) not in cross for (u,v),(a,b) in combinations(S,2)))
        acc=F(0)
        for t in range(1<<m):
            active=[e for j,e in enumerate(E) if t>>j&1]
            rank=brank([sum(1<<v for v in r if (u,v) in active or (v,u) in active) for u in l])
            exp=sum((((patterns>>u)&(patterns>>v))&1) for u,v in active)
            W=(1-2*(exp%2+0*patterns)).reshape([2]*m,order='F').transpose(l+r).reshape(2**len(l),-1)
            s=np.linalg.svd(W,compute_uv=False)**2/(1<<m)
            np.testing.assert_allclose(s[:2**rank],2.**(-rank),atol=1e-12)
            assert (s[2**rank:]<1e-12).all()
            acc+=F(1,2**rank)
            checks+=1
        assert acc/(1<<m)<=F(3,4)**p
    print('Five-cycle cut/control spectra:',checks)
    count=0
    def e3(v):return comb(v.bit_count(),3)%2
    for tri in combinations(range(5),3):
        for val in product([0,1],repeat=2):
            bitlist=[i for i in range(5) if i not in tri]
            off=sum(a<<j for a,j in zip(val,bitlist))
            assert sum(e3(off+sum(a<<j for a,j in zip(bits,tri))) for bits in product([0,1],repeat=3))%2==1
            count+=1
    print('Five-bit group restrictions with cubic coefficient one:',count)

def b25():
    # Fixed six-bit cubic instantiation. Use the exact branch sum
    # to avoid allocating the entire state on 2r+1 qubits.
    r=6
    def P(a):return comb((a&31).bit_count(),3)%2 ^ ((a&49)==49)
    def q(b):return sum(((b>>i)&1)*((b>>(i+1))&1) for i in range(0,r,2))%2
    a=np.arange(1<<r)
    H=np.array([[(-1)**((int(i)&int(j)).bit_count()) for j in a] for i in a],dtype=np.int64)
    for v in (0,1,7,31,49,63):
        total=0
        for h,i in product(range(2),repeat=2):
            f=np.array([[(-1)**(P(u)+((u^v)&b).bit_count()+h*q(b)) for b in range(1<<r)] for u in range(1<<r)],dtype=np.int64)
            g=np.array([[(-1)**(P(d^v)+P(v)+((d^v)&c).bit_count()+i*(q(c)+1)) for d in range(1<<r)] for c in range(1<<r)],dtype=np.int64)
            total+=(-1)**(h*i)*int((f*(H@g@H)).sum())
        beta=sum((-1)**P(j) for j in range(1<<r))
        assert total==(-1)**P(v)*((1<<(3*r))+(1<<r)*beta**2)
    print('Integer Walsh overlap checks: 6 shifts with both signs')
if __name__=='__main__':
    cancellation()
    graph_check()
    b25()
