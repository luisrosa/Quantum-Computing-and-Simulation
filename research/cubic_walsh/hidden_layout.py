"""Reference implementation of the zero-radical rectangular layout theorem.

Input: a width n and two sets of integer monomial masks of degree <=3
in paired binary coordinates. The empty monomial has mask 0. Returned
bases are lists of integer vectors. No Walsh-value or gap oracle is used.
Educational implementation, not optimized. Python 3.10+, standard library.
"""
from fractions import Fraction
from itertools import combinations, product

def indices(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a ^= t

def linear_combination(xs,mask):
    ans=0
    for j in indices(mask):
        ans ^= xs[j]
    return ans

def standard(n):
    return tuple(1<<i for i in range(n))

def basis(vectors):
    piv={}
    for x in vectors:
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=x
                break
            x^=piv[i]
    return tuple(piv.values())

def kernel(rows,n):
    piv={x.bit_length()-1:x for x in basis(rows)}
    for i in range(n):
        if i in piv: continue
        x=1<<i
        for j in sorted(piv):
            if (piv[j]&x).bit_count()&1:x |= 1<<j
        yield x

def transpose(A):
    return tuple(sum(1<<i for i,col in enumerate(A) if col&v) for v in standard(len(A)))

def compose(A,B):
    return tuple(linear_combination(A,x) for x in B)

def tensor(n,terms):
    T=[[0]*n for _ in range(n)]
    for x in terms:
        if x<0 or x>=1<<n or x.bit_count()>3: raise ValueError('invalid monomial mask')
        if x.bit_count()==3:
            for i,j in combinations(indices(x),2):
                k=x^(1<<i)^(1<<j)
                T[i][j]^=k
                T[j][i]^=k
    return T

def triple(T,x,y,z):
    w=0
    for i in indices(x):w ^= linear_combination(T[i],y)
    return (w&z).bit_count()&1

def projections(T):
    """Finest direct summands via binary centroid, returned as column maps."""
    n=len(T)
    if len(basis(x for r in T for x in r))<n:
        raise ValueError("nonzero radical: this routine requires the exact-layout hypothesis")
    # T(Ae_i,e_j,e_k) = T(e_i,Ae_j,e_k). Test all slot permutations.
    equations=((T[j][k]<<(i*n))^(T[i][k]<<(j*n))
               for i,j,k in product(range(n),repeat=3))
    cent=list(kernel(equations,n*n))
    def unpack(c):
        return tuple((c>>(i*n))&((1<<n)-1) for i in range(n))
    def pack(M):
        return sum(x<<(i*n) for i,x in enumerate(M))
    diffs=[pack(compose(unpack(c),unpack(c)))^c for c in cent]
    fixed=list(kernel((sum(((w>>i)&1)<<j for j,w in enumerate(diffs))
                       for i in range(n*n)),len(cent)))
    blocks=[standard(n)]
    for a in fixed:
        E=unpack(linear_combination(cent,a))
        assert compose(E,E)==E
        parts=[]
        for B in blocks:
            U=compose(E,B)
            V=tuple(x^y for x,y in zip(B,U))
            parts.extend(C for C in [U,V] if any(C))
        blocks=parts
    for B in blocks:
        assert compose(B,B)==B
    return blocks

def value(poly,x):
    return sum(1 for a in poly if x&a==a)&1

def constraints(T,f,E,D,own,opp,eq,clauses):
    for j,e in enumerate(E):
        cells=[basis(compose(e,d)) for d in D]
        ids=[i for i,C in enumerate(cells) if C]
        for u,v,w in product(ids,repeat=3):
            if u>v or v>w:continue
            if any(triple(T,x,y,z) for x,y,z in product(cells[u],cells[v],cells[w])):
                eq.add((own+j,opp+u,opp+v,opp+w))
        for i,e0 in enumerate(E):
            if j==i:continue
            for u in ids:
                if any(value(f,x^y)^value(f,x)^value(f,y)^value(f,0)
                       for x,y in product(basis(e0),cells[u])):
                    clauses.add((own+i,own+j,opp+u))

def binary_solutions(eq,count):
    A=[]
    for v,x,y,z in sorted(eq):
        row=[Fraction(0)]*count+[Fraction(2)]
        for j in [v,v,x,y,z]:row[j]+=1
        A.append(row)
    piv=[]
    for j in range(count):
        pos=len(piv)
        k=next((k for k in range(pos,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[pos]=A[pos],A[k]
        A[pos]=[x/A[pos][j] for x in A[pos]]
        for k,row in enumerate(A):
            if k!=pos and row[j]:
                A[k]=[x-row[j]*y for x,y in zip(row,A[pos])]
        piv.append(j)
    assert all(not any(row) for row in A[len(piv):]) # all-2/5 rational solution
    free=[j for j in range(count) if j not in piv]
    for assignment in product([0,1],repeat=len(free)):
        x=[0]*count
        for j,u in zip(free,assignment):x[j]=u
        for j,row in zip(piv,A):
            x[j]=row[-1]-sum(row[k]*x[k] for k in free)
        if all(u in (0,1) for u in x):
            yield tuple(map(int,x)),len(free)

def dual_basis(cols):
    n=len(cols)
    rows=[x|(1<<(n+i)) for i,x in enumerate(cols)]
    for i in range(n):
        j=next(j for j in range(i,n) if rows[j]>>i&1)
        rows[i],rows[j]=rows[j],rows[i]
        for j in range(n):
            if i!=j and rows[j]>>i&1:rows[j]^=rows[i]
    return transpose(tuple(r>>n for r in rows))

def layouts(n,f,g):
    """Yield verified candidates for the exact zero-radical layout."""
    assert n>=1
    F,G=tensor(n,f),tensor(n,g)
    E=projections(F)
    D=[transpose(C) for C in projections(G)]
    a=len(E)
    neq=[(i,a+j) for i,e in enumerate(E) for j,d in enumerate(D)
         if any(compose(e,d)) or any(compose(d,e))]
    eq,clauses=set(),set()
    constraints(F,f,E,D,0,a,eq,clauses)
    constraints(G,g,[transpose(d) for d in D],[transpose(e) for e in E],
                a,0,eq,clauses)
    for x,nu in binary_solutions(eq,a+len(D)):
        if any(x[i] and x[j] for i,j in neq):continue
        if any(x[i] and not x[j] and not x[k] for i,j,k in clauses):continue
        def select(L,x):
            return tuple(linear_combination(v,sum(c<<j for j,c in enumerate(x))) for v in zip(*L))
        P,Q=select(E,x[:a]),select(D,x[a:])
        H=tuple(p^q^u for p,q,u in zip(P,Q,standard(n)))
        groups=[basis(M) for M in (P,Q,H)]
        cols=sum(groups,())
        assert len(basis(cols))==len(cols)==n
        yield dict(widths=tuple(map(len,groups)),left=cols,right=dual_basis(cols),
                   nullity=nu,blocks=(a,len(D)))
