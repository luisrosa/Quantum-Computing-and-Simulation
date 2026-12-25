"""Exact rational two-mode reference. Site i is bit i; H is unnormalized.
Only the fixed-order, bounded excursion/rank language is claimed. The
proofs are in notes N6. No dense boundary enumeration in the API.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from controlled_cubic import Affine, add, substitute
from controlled_gaussian_kernels import BoundaryKernel, GaussianChart, normalize_kernel
from controlled_layered import affine_solution
from controlled_rerepresentation import (gaussian_sum_mass, gaussian_overlap,
    recognize_gaussian_sum, _real_clifford_update)


def mm(A, B):
    return tuple(tuple(sum((A[i][k]*B[k][j] for k in range(len(B))), F(0))
                       for j in range(len(B[0]))) for i in range(len(A)))


def inv(A):
    n=len(A)
    rows=[list(map(F,a))+[F(i==j) for j in range(n)] for i,a in enumerate(A)]
    for j in range(n):
        p=next((i for i in range(j,n) if rows[i][j]),None)
        if p is None:raise ArithmeticError('singular pivot')
        rows[p],rows[j]=rows[j],rows[p];d=rows[j][j];rows[j]=[v/d for v in rows[j]]
        for i in range(n):
            if i!=j and rows[i][j]:
                c=rows[i][j];rows[i]=[x-c*y for x,y in zip(rows[i],rows[j])]
    return tuple(tuple(a[n:]) for a in rows)


@dataclass(frozen=True)
class GSum:
    n:int
    terms:tuple[BoundaryKernel,...]

    def __post_init__(self):
        if not isinstance(self.n,int) or self.n<0 or any(g.boundary_bits!=self.n for g in self.terms):
            raise ValueError('invalid Gaussian boundary')
        for g in self.terms:g.validate()
    def value(self,x):
        if not isinstance(x,int) or not 0<=x<1<<self.n:raise ValueError('invalid address')
        return sum((g.value(x) for g in self.terms),F(0))
    def mass(self,prefix=(),parity=None):
        eq=tuple(Affine(1<<i,b) for i,b in prefix)
        if parity is not None:eq+=(Affine(*parity),)
        return gaussian_sum_mass(self.terms,equations=eq)
    def scaled(self,c):
        return GSum(self.n,tuple(BoundaryKernel(self.n,g.phase,g.support,F(c)*g.kappa)
                                for g in self.terms if c*g.kappa))
    def plus(self,other):
        if self.n!=other.n:raise ValueError('boundary mismatch')
        return GSum(self.n,self.terms+other.terms)
    def slice(self,fixed):
        images=[];j=0
        for i in range(self.n):
            if i in fixed:images.append(Affine(0,fixed[i]))
            else:images.append(Affine(1<<j));j+=1
        out=[]
        for g in self.terms:
            z,_=normalize_kernel(GaussianChart(0,j,substitute(g.phase,images),
                             tuple(q.compose(images) for q in g.support),g.kappa))
            if z.kappa:out.append(z)
        return GSum(j,tuple(out))
    def tensor(self,other):
        n=self.n+other.n
        return GSum(n,tuple(BoundaryKernel(n,add(a.phase,frozenset(m<<self.n for m in b.phase)),
                    a.support+tuple(Affine(q.mask<<self.n,q.const) for q in b.support),a.kappa*b.kappa)
                    for a in self.terms for b in other.terms))
    def update(self,gate):
        if gate[0]!='CCZ':
            return GSum(self.n,tuple(z for g in self.terms if (z:=_real_clifford_update(g,gate)).kappa))
        out=list(self.terms)
        for g in self.terms:
            z,_=normalize_kernel(GaussianChart(0,self.n,g.phase,g.support+
                              tuple(Affine(1<<i,1) for i in gate[1:]),-2*g.kappa))
            if z.kappa:out.append(z)
        return GSum(self.n,tuple(out))
    def parity(self,mask):
        return sum((gaussian_overlap(a,b,parity=mask) for a in self.terms for b in self.terms),F(0))


I2=((1,0),(0,1));Z2=((1,0),(0,-1));X2=((0,1),(1,0));XZ2=((0,-1),(1,0))
P1=((0,0),(0,1));H2=((1,1),(1,-1))

@dataclass(frozen=True)
class TT:
    cores:tuple
    def __post_init__(self):
        if not self.cores:raise ValueError('train needs at least one site')
        left=1
        for core in self.cores:
            if len(core)!=2 or len(core[0])!=left or len(core[1])!=left:
                raise ValueError('incompatible train bonds')
            right=len(core[0][0])
            if right<1 or any(len(row)!=right or any(not isinstance(v,(int,F)) for v in row) for mat in core for row in mat):
                raise ValueError('invalid rational train core')
            left=right
        if left!=1:raise ValueError('right boundary must have dimension one')
    @property
    def n(self):return len(self.cores)
    def value(self,x):
        if not isinstance(x,int) or not 0<=x<1<<self.n:raise ValueError('invalid address')
        row=((F(1),),)
        for i,core in enumerate(self.cores):row=mm(row,core[(x>>i)&1])
        return row[0][0]
    def product_expectation(self,ops=None):
        ops=ops or {};env=((F(1),),)
        for i,(A,B) in enumerate(self.cores):
            O=ops.get(i,I2);d=len(A[0]);nxt=[[F(0) for _ in range(d)] for _ in range(d)]
            for p in range(2):
                for q in range(2):
                    w=O[p][q]
                    if not w:continue
                    L,R=(A,B)[p],(A,B)[q];tmp=mm(env,R)
                    for a in range(d):
                        for b in range(d):
                            nxt[a][b]+=w*sum((L[x][a]*tmp[x][b] for x in range(len(L))),F(0))
            env=tuple(map(tuple,nxt))
        return env[0][0]
    def mass(self,prefix=(),parity=None):
        fixed=dict(prefix)
        if len(fixed)!=len(prefix) or any(not isinstance(i,int) or not 0<=i<self.n or b not in (0,1) for i,b in fixed.items()):raise ValueError('invalid prefix')
        if parity is not None and (not isinstance(parity[0],int) or not 0<=parity[0]<1<<self.n or parity[1] not in (0,1)):raise ValueError('invalid parity')
        ops={i:((1-b,0),(0,b)) for i,b in fixed.items()}
        plain=self.product_expectation(ops)
        if parity is None:return plain
        mask,c=parity;sign=1
        for i in range(self.n):
            if mask>>i&1:
                if i in fixed:sign*=(-1)**fixed[i]
                else:ops[i]=Z2
        return (plain+(-1)**c*sign*self.product_expectation(ops))/2
    def parity(self,mask):return self.product_expectation({i:Z2 for i in range(self.n) if mask>>i&1})
    def scaled(self,c):
        first=tuple(tuple(tuple(F(c)*x for x in row) for row in A) for A in self.cores[0])
        return TT((first,)+self.cores[1:])
    def plus(self,other):
        if self.n!=other.n:raise ValueError('boundary mismatch')
        out=[]
        for i,(X,Y) in enumerate(zip(self.cores,other.cores)):
            core=[]
            for A,B in zip(X,Y):
                if self.n==1:mat=((A[0][0]+B[0][0],),)
                elif i==0:mat=(A[0]+B[0],)
                elif i==self.n-1:mat=A+B
                else:mat=tuple(row+(F(0),)*len(B[0]) for row in A)+tuple((F(0),)*len(A[0])+row for row in B)
                core.append(mat)
            out.append(tuple(core))
        return TT(tuple(out))
    def tensor(self,other):return TT(self.cores+other.cores)
    def slice(self,fixed):
        carry=((F(1),),);out=[]
        for i,core in enumerate(self.cores):
            if i in fixed:carry=mm(carry,core[fixed[i]])
            else:
                out.append(tuple(mm(carry,A) for A in core));d=len(core[0][0])
                carry=tuple(tuple(F(j==k) for k in range(d)) for j in range(d))
        if not out:raise ValueError('scalar slice not used by cross algorithm')
        out[-1]=tuple(mm(A,carry) for A in out[-1]);return TT(tuple(out))
    def local_product(self,ops):
        out=[]
        for i,(A,B) in enumerate(self.cores):
            O=ops.get(i,I2)
            out.append(tuple(tuple(tuple(O[b][0]*A[x][y]+O[b][1]*B[x][y] for y in range(len(A[0])))
                            for x in range(len(A))) for b in range(2)))
        return TT(tuple(out))
    def update(self,gate):
        name=gate[0]
        if name in ('H','Z'):return self.local_product({gate[1]:H2 if name=='H' else Z2})
        if name in ('CZ','CCZ'):return self.plus(self.local_product({i:P1 for i in gate[1:]}).scaled(-2))
        raise ValueError('literal alphabet H,Z,CZ,CCZ required')


def point_from_mass(n,mass):
    if mass(())<=0:raise ValueError('nonzero mass required')
    p=[];x=0
    for i in range(n):
        b=int(mass(tuple(p)+((i,0),))==0);p.append((i,b));x|=b<<i
    return x


def rank_cross(v,split,R):
    if not isinstance(R,int) or not 0<split<v.n or R<0:raise ValueError('invalid cut/cap')
    a,b=split,v.n-split;I=[];K=[];mi=();W=v
    while W.mass()!=0:
        u=point_from_mass(v.n,W.mass);I.append(u&((1<<a)-1));K.append(u>>a)
        M=tuple(tuple(v.value(x|(y<<a)) for y in K) for x in I);mi=inv(M)
        if len(I)>R:return {'status':'rank_exceeds_cap','rows':tuple(I),'cols':tuple(K),'minor':M}
        C=[v.slice({a+i:(y>>i)&1 for i in range(b)}) for y in K]
        D=[v.slice({i:(x>>i)&1 for i in range(a)}) for x in I];W=v
        for i in range(len(I)):
            for j in range(len(I)):
                if mi[i][j]:W=W.plus(C[i].tensor(D[j]).scaled(-mi[i][j]))
    return {'status':'exact','rows':tuple(I),'cols':tuple(K),'inverse':mi,'rank':len(I)}


def to_train(v,R):
    if v.n<1 or not isinstance(R,int) or R<1:raise ValueError('positive wire count and rank cap required')
    if not v.mass():return {'status':'exact','train':TT(tuple((((F(0),),),((F(0),),)) for _ in range(v.n))),'ranks':(0,)*(v.n-1)}
    I=(0,);out=[];ranks=[]
    for t in range(1,v.n):
        p=rank_cross(v,t,R)
        if p['status']!='exact':return {**p,'cut':t}
        K=p['cols'];mi=p['inverse'];ranks.append(p['rank'])
        out.append(tuple(mm(tuple(tuple(v.value(x|(bit<<(t-1))|(y<<t)) for y in K) for x in I),mi) for bit in range(2)))
        I=p['rows']
    out.append(tuple(tuple((v.value(x|(bit<<(v.n-1))),) for x in I) for bit in range(2)))
    return {'status':'exact','train':TT(tuple(out)),'ranks':tuple(ranks)}


def recognize_train(v):
    n=v.n;T=v.mass()
    if not T:return BoundaryKernel(n,kappa=F(0))
    a=point_from_mass(n,v.mass);B=[]
    while True:
        ds=affine_solution(tuple(Affine(b) for b in B),n)[1]
        bad=next((d for d in ds if v.mass(parity=(d,1^((d&a).bit_count()&1)))>0),None)
        if bad is None:break
        par=(bad,1^((bad&a).bit_count()&1));B.append(point_from_mass(n,lambda p:v.mass(p,par))^a)
    support=tuple(Affine(d,(d&a).bit_count()&1) for d in ds);k=v.value(a);r=len(B);f=[];m=[[0]*r for _ in range(r)]
    for b in B:
        u=v.value(a^b)
        if u not in (k,-k):return None
        f.append(int(u==-k))
    for i,j in combinations(range(r),2):
        u=v.value(a^B[i]^B[j])
        if u not in (k,-k):return None
        m[i][j]=m[j][i]=int(u==-k)^f[i]^f[j]
    q=frozenset([1<<i for i in range(r) if f[i]]+[(1<<i)|(1<<j) for i,j in combinations(range(r),2) if m[i][j]])
    for i,b in enumerate(B):
        ell=affine_solution(tuple(Affine(bj,m[i][j]) for j,bj in enumerate(B)),n)[0]
        ops={j:(I2,Z2,X2,XZ2)[2*((b>>j)&1)+((ell>>j)&1)] for j in range(n)}
        if (-1)**(f[i]^((ell&a).bit_count()&1))*v.product_expectation(ops)!=T:return None
    coords=[]
    for i in range(r):
        ell=affine_solution(tuple(Affine(bj,int(i==j)) for j,bj in enumerate(B)),n)[0]
        coords.append(Affine(ell,(ell&a).bit_count()&1))
    return BoundaryKernel(n,substitute(q,coords),support,k)


def simulate(n,gates,*,k,R,input_bits=0,parity=1):
    if any(not isinstance(x,int) for x in (n,k,R,input_bits,parity)) or n<1 or k<0 or R<1 or not 0<=input_bits<1<<n or not 0<=parity<1<<n:raise ValueError('invalid input')
    arities={'H':1,'Z':1,'CZ':2,'CCZ':3};gates=tuple(tuple(g) for g in gates)
    for g in gates:
        if not g or g[0] not in arities or len(g)!=arities[g[0]]+1 or len(set(g[1:]))!=len(g)-1 or any(not isinstance(i,int) or not 0<=i<n for i in g[1:]):raise ValueError('invalid literal gate')
    G=GSum(n,(BoundaryKernel(n,support=tuple(Affine(1<<i,(input_bits>>i)&1) for i in range(n))),))
    # Basis preparation is already a rank-one train.
    T=TT(tuple(tuple(((F(b==((input_bits>>i)&1)),),) for b in (0,1)) for i in range(n)))
    H=gap=0;history=[]
    for j,g in enumerate(gates):
        Gnew=G.update(g) if G is not None else None;Tnew=T.update(g) if T is not None else None
        H+=g[0]=='H';gap+=g[0]=='CCZ';candidate=None
        if Gnew is not None:
            rec=recognize_gaussian_sum(Gnew.terms,boundary_bits=n)
            if rec['is_gaussian']:candidate=rec['kernel']
        elif Tnew is not None:candidate=recognize_train(Tnew)
        if candidate is not None:G=GSum(n,(candidate,));gap=0
        else:G=Gnew if gap<=k else None
        source=Tnew if Tnew is not None else Gnew
        result=to_train(source,R);T=result.get('train')
        history.append({'cut':j+1,'gaussian':G is not None,'train':T is not None,'gap':gap,
                        'return':candidate is not None,'train_ranks':result.get('ranks')})
        if G is None and T is None:return {'status':'unresolved','history':history,'next_gate':j+1}
    state=G if G is not None else T
    if state.mass()!=1<<H:raise ArithmeticError('normalization failed')
    return {'status':'exact','value':state.parity(parity)/(1<<H),'state':state,'hadamards':H,'history':history}


def sample_ticket(state,H,ticket):
    if not isinstance(H,int) or H<0 or not isinstance(ticket,int) or not 0<=ticket<1<<H or state.mass()!=1<<H:raise ValueError('invalid ticket/normalization')
    p=[];u=0
    for i in range(state.n):
        m=state.mass(tuple(p)+((i,0),))
        if m.denominator!=1:raise ArithmeticError('nondyadic count')
        b=int(ticket>=m)
        if b:ticket-=m;u|=1<<i
        p.append((i,b))
    return u
