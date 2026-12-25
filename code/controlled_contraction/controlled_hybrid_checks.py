"""Finite independent checks for the rational exact hybrid implementation.
Dense enumeration is confined to the small oracles in this test file.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import product
import json,random
from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum,TT,rank_cross,to_train,recognize_train,simulate,sample_ticket
from controlled_rerepresentation_checks import dense_circuit, random_phase


def dense_rank(A):
    a=[list(map(F,row)) for row in A];r=0
    for j in range(len(a[0])):
        p=next((i for i in range(r,len(a)) if a[i][j]),None)
        if p is None:continue
        a[r],a[p]=a[p],a[r];d=a[r][j];a[r]=[x/d for x in a[r]]
        for i in range(r+1,len(a)):
            c=a[i][j];a[i]=[x-c*y for x,y in zip(a[i],a[r])]
        r+=1
    return r


def dense_train(v,n):
    # Uncompressed explicit prefix tree. Used ONLY as an independent test input.
    if n==1:return TT(((( (F(v[0]),),),((F(v[1]),),)),))
    cores=[]
    for t in range(n-1):
        cores.append(tuple(tuple(tuple(F(j==i+(b<<t)) for j in range(1<<(t+1))) for i in range(1<<t)) for b in (0,1)))
    cores.append(tuple(tuple((F(v[i+(b<<(n-1))]),) for i in range(1<<(n-1))) for b in (0,1)))
    return TT(tuple(cores))


def dense_gaussian(v):
    sup=[i for i,x in enumerate(v) if x]
    if not sup:return True
    a=sup[0];k=v[a];B=[];span={0}
    for u in sup:
        d=u^a
        if d not in span:B.append(d);span|={x^d for x in span}
    if len(sup)!=len(span) or any(v[i] not in (k,-k) for i in sup):return False
    vals=[0]*(1<<len(B))
    for t in range(len(vals)):
        u=a
        for i,b in enumerate(B):
            if t>>i&1:u^=b
        vals[t]=int(v[u]==-k)
    for i in range(len(B)):
        for t in range(len(vals)):
            if t>>i&1:vals[t]^=vals[t^(1<<i)]
    return all(not c for t,c in enumerate(vals) if t.bit_count()>2)


def run_checks():
    rng=random.Random(1901);counts={'rank_tests':0,'boundary_values':0,'recognition_tests':0,'circuit_tests':0,'tickets':0}
    for trial in range(9):
        n=2+trial%3
        g=GSum(n,tuple(BoundaryKernel(n,random_phase(rng,n),tuple(Affine(rng.randrange(1<<n),rng.randrange(2)) for _ in range(trial%2)),F(rng.randrange(-2,3))) for _ in range(1+trial%3)))
        vals=[g.value(x) for x in range(1<<n)];tt=dense_train(vals,n)
        for cut in range(1,n):
            exact=dense_rank([[vals[x|(y<<cut)] for y in range(1<<(n-cut))] for x in range(1<<cut)])
            for source in (g,tt):
                for cap in (max(0,exact-1),exact):
                    r=rank_cross(source,cut,cap);assert (r['status']=='exact')==(exact<=cap)
                    if r['status']=='exact':assert r['rank']==exact
                    else:assert len(r['minor'])==cap+1 and dense_rank(r['minor'])==cap+1
                    counts['rank_tests']+=1
        for source in (g,tt):
            r=to_train(source,1<<(n//2));assert r['status']=='exact'
            assert [r['train'].value(x) for x in range(1<<n)]==vals;counts['boundary_values']+=len(vals)
        rec=recognize_train(tt);assert (rec is not None)==dense_gaussian(vals)
        if rec is not None:assert [rec.value(x) for x in range(1<<n)]==vals
        counts['recognition_tests']+=1
    # All two-bit ternary vectors plus random three-bit vectors. The oracle
    # computes the complete Mobius ANF, not the recognizer's Pauli tests.
    for n,vs in ((2,product((-1,0,1),repeat=4)),(3,([rng.randrange(-1,2) for _ in range(8)] for _ in range(24)))):
        for v in vs:
            r=recognize_train(dense_train(v,n));assert (r is not None)==dense_gaussian(v)
            if r is not None:assert [r.value(x) for x in range(1<<n)]==list(v)
            counts['recognition_tests']+=1
    for trial in range(6):
        gates=[('H',i) for i in range(3)]+[('CCZ',0,1,2)]*2+[rng.choice([('H',0),('H',2),('CZ',0,2),('Z',1),('CCZ',0,1,2)]) for _ in range(4)]
        x=trial%8;p=trial%8;out=simulate(3,gates,k=0,R=2,input_bits=x,parity=p)
        v,h=dense_circuit(3,gates,x);assert out['status']=='exact' and [out['state'].value(i) for i in range(8)]==v
        assert out['value']==F(sum(a*a*(-1)**((i&p).bit_count()%2) for i,a in enumerate(v)),1<<h)
        counts['circuit_tests']+=1
        tickets=[0]*8
        for i in range(1<<h):tickets[sample_ticket(out['state'],h,i)]+=1;counts['tickets']+=1
        assert tickets==[a*a for a in v]
    # Wide Gaussian prefix, then low-rank non-Gaussian prefix; both mode
    # switches occur. With the bell pairs kept, a cap failure is explicit.
    bell=[('H',0),('H',3),('CZ',0,3),('H',3),('H',1),('H',4),('CZ',1,4),('H',4)]
    local=[('H',i) for i in range(3)]+[('CCZ',0,1,2)]
    gates=bell+list(reversed(bell))+local+[('CCZ',0,1,2)]
    out=simulate(5,gates,k=0,R=2);v,h=dense_circuit(5,gates)
    assert out['status']=='exact' and [out['state'].value(i) for i in range(32)]==v
    assert any(r['gaussian'] and not r['train'] for r in out['history'])
    assert any(r['train'] and not r['gaussian'] for r in out['history'])
    assert out['history'][-1]['gaussian'];counts['circuit_tests']+=1
    assert simulate(3,local,k=0,R=1)['status']=='unresolved'
    return {'all_checks_passed':True,**counts,'mode_switches_verified':True,'explicit_cap_failure_verified':True}

if __name__=='__main__':print(json.dumps(run_checks(),indent=2))
