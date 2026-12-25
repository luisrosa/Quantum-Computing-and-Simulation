"""Finite regression checks for the cubic isolation section. Python 3.10+, no dependencies.
The asymptotic proof and the earlier B-series results are not certified by this script.
"""
from itertools import product, combinations
from fractions import Fraction
from random import Random

def parity(x):
    return x.bit_count() & 1

def walsh(a):
    a = list(a)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                a[j], a[j + step] = a[j] + a[j + step], a[j] - a[j + step]
        step *= 2
    return a

def rank(xs):
    b = {}
    for x in xs:
        while x:
            i = x.bit_length()
            if i not in b:
                b[i] = x
                break
            x ^= b[i]
    return len(b)

def small_widths():
    pairs = 0
    for n in (1,2,3):
        N = 1 << n
        signs = list(product((-1,1), repeat=N))
        for x in signs:
            w = walsh(x)
            for y in signs:
                p = abs(sum(u*v for u,v in zip(w,y)))
                assert p*p == N**3 or (p*2**15)**2 <= N**3*(2**15-1)**2
                pairs += 1
    print("All Boolean pairs, dimensions 1 through 3:", pairs)

def twice(x):
    # Multiply each two-bit coordinate by w, with w^2+w+1=0.
    lo, hi = x & 0x55, (x >> 1) & 0x55
    return hi | ((lo ^ hi) << 1)

def mul(a,b):
    return (a if b & 1 else 0) ^ (twice(a) if b & 2 else 0)

def trace_test(rng):
    # F4 determinant cubic from B.24, arbitrary linear/quadratic completions.
    N = 64
    def c(x):
        return mul(mul(x & 3, (x >> 2) & 3), x >> 4) >> 1
    shifts = [rng.randrange(N) for _ in range(6)]
    def f(x):
        return c(x) ^ sum((x >> i & 1)*parity(h & x) for i,h in enumerate(shifts))%2
    supports = {}
    for x in range(1,N):
        a = walsh((-1)**(f(t)^f(t^x)) for t in range(N))
        assert set(map(abs,a)) == {0,16}
        s = supports[x] = {k for k,b in enumerate(a) if b}
        k0 = min(s)
        assert s == {k for k in range(N) if not parity((k^k0)&x)
                     and not parity((k^k0)&twice(x))}
    # In 6 bits three independent F4 lines span the whole space.
    counts = [0,0]
    for x,y,z in combinations(range(1,N),3):
        if rank((x,twice(x),y,twice(y),z,twice(z))) < 6:
            continue
        t = supports[x]&supports[y]&supports[z]
        assert len(t)==1
        counts[int(bool(t&supports[x^y^z]))] += 1
    print("Trace cubic direct triples, fourth support misses / hits:", counts)

def transport_test(rng):
    # Synthetic F4-line kernel model in F4^4. This is a linear-algebra
    # fixture; it need not be realized by a cubic third difference.
    successes = 0
    half_checks = 0
    for _ in range(20000):
        e,x,y,z = [rng.randrange(256) for _ in range(4)]
        if rank([v for a in (e,x,y,z) for v in (a,twice(a))]) != 8:
            continue
        def L(a):
            return (0,a,twice(a),a^twice(a))
        def relation(a,b):
            r = [(u,v) for u in L(a) for v in L(b)
                 if twice(e)^u^v in L(e^a^b)]
            assert len(r)==1
            return r[0]
        jx,jy = relation(x,y)
        assert relation(x,z)[0]==jx
        assert relation(e^x^y,y)[0]==twice(e)^jx^jy
        assert jx==twice(x) and jy==twice(y)
        successes += 1
        if half_checks < 64:
            # Add only one independent constraint to a fourth kernel:
            # the number of allowable columns halves, despite arbitrary offsets.
            constraints = [e,twice(e),x,twice(x),y,twice(y)]
            v = rng.randrange(256)
            s = [k for k in range(256) if all(not parity((k^v)&a) for a in constraints)]
            assert len(s)==4 and sum(parity((k^v)&z) for k in s)==2
            half_checks += 1
    assert successes > 1000 and half_checks==64
    print("Fourfold direct transport tests:",successes,"halving checks:",half_checks)

def constants():
    # Counts at the worst allowed density and corank d=2.
    r = Fraction(1,4096)
    eta = Fraction(1,16384)
    q = 2*(24*eta+r/4+4*r*Fraction(5,4))
    assert q <= 23*r
    theta = 3*q + r*Fraction(21,16)
    gamma = 4*theta
    assert theta < Fraction(1,40)
    assert 1-2*theta-gamma/(1-2*gamma)>Fraction(3,4)
    # a=log_{4/3}(2)>2. Check the rational sufficient conditions.
    assert Fraction(99,100)*Fraction(8,5)**2 > 2
    assert 1-8*Fraction(1,2**14)-r > Fraction(99,100)
    for n in range(16,10001):
        s=n-12
        assert 3**4 * (1<<s) >= s**4
        assert 3*(2+3)<4096
        # Extremal even ranks in the <=1/2, <=5/8 and <3/4 ranges.
        for num,den in [(1,2),(5,8),(3,4)]:
            m = (12 + (num*s-(num==3))//den)//2*2
            k=max(m-12,1)
            if num==1:
                assert s*s >= 4*k*k
            elif num==5:
                assert 99*s*s > 2*100*k*k
            else:
                assert 4*k<=3*s-1
                if 8*k>5*s:
                    assert 4*(2*(n-m)-n)<-48-s
    print("Exact inequalities and descent boundaries passed through width 10,000.")

if __name__ == '__main__':
    rng = Random(20261221)
    small_widths()
    trace_test(rng)
    transport_test(rng)
    constants()
