"""Finite checks of Walsh transforms, affine slices and inversion. Run on Python >=3.10, standard library only.
All comparisons are exact integer identities. These are finite tests, not proofs.
"""
from itertools import combinations, product

def sign(t):
    return -1 if t & 1 else 1

def parity(x):
    return x.bit_count() & 1

def transform(v):
    return [sum(sign(parity(i & j))*a for j, a in enumerate(v)) for i in range(len(v))]

def check_affinity():
    # Every degree <=3 function on four bits has even truth-table parity.
    # Conversely dimension is 15. At m=2 all slope and sign functions are allowed.
    nontarget = maxbad = 0
    for bits in range(1<<15):
        truth = bits | (parity(bits)<<15)
        rows = [transform([sign(truth >> (4*d+c)) for c in range(4)]) for d in range(4)]
        if all(max(map(abs, row)) == 4 for row in rows):
            continue
        nontarget += 1
        # Max over all F,h independently for each a, denominator 16.
        score = sum(max(abs(row[a]) for row in rows) for a in range(4))
        assert score <= 12
        maxbad = max(maxbad,score)
    assert nontarget == (1<<15) - (1<<12) and maxbad == 12
    print("4 bits: all 32768 g; non-affine slices in", nontarget, "cases; extremum", maxbad,"/16")

def check_formulas():
    # Coordinates a,b on one side and c,d on the other, low bits first.
    dim = 8
    labels = range(dim)
    triangle = lambda a: a ^ (4 if a & 3 == 3 else 0)
    identity = lambda a: a
    h = lambda a: (a == 7)
    rows = 0
    for F,G,flip in product([identity,triangle],[identity,triangle],[0,1]):
        ell = lambda d: h(G(d)) ^ flip
        f = [sign(h(a) ^ parity(b & F(a))) for b in labels for a in labels]
        g = [sign(ell(d) ^ parity(c & G(d))) for d in labels for c in labels]
        exact = sum(x*y for x,y in zip(transform(f),g))
        predicted = dim**2*sum(sign(h(a)^ell(F(a))) for a in labels if G(F(a))==a)
        assert exact == predicted
        if F is G:
            assert exact == sign(flip)*dim**3
        rows += 1
    f = [sign(parity(a & b)) for b in labels for a in labels]
    g = [sign(parity(c & d) ^ (c==7)) for d in labels for c in labels]
    assert sum(x*y for x,y in zip(transform(f),g))*4 == 3*dim**3
    print("6 bits:",rows,"two-multiplier comparisons; sharp 3/4 pure cubic example")

def gf8_inv(a):
    def mul(x, y):
        out = 0
        for _ in range(3):
            if y & 1:
                out ^= x
            x <<= 1
            if x & 8:
                x ^= 11
            y >>= 1
        return out
    if a == 0:
        return 0
    return next(b for b in range(1,8) if mul(a,b) == 1)

def inverse_variations(d):
    # Binary matrices packed by columns. Map R to (I+R)^(-1)+I if defined.
    unit = [1<<i for i in range(d)]
    def pack(cols):
        return sum(x<<(i*d) for i,x in enumerate(cols))
    identity = pack(unit)
    matrices = {}
    for cols in product(range(1<<d), repeat=d):
        images = [0]
        for c in cols:
            images.extend([c^x for x in images])
        if len(set(images)) == len(images):
            matrices[pack(cols)^identity] = pack([images.index(u) for u in unit])^identity
    return matrices

def check_inversion(d):
    inv = inverse_variations(d)
    H = [gf8_inv(x) for x in range(8)]
    candidates = solutions = 0
    spaces = set()
    # Every binary linear R on a three-bit label is determined by a,b,c.
    # Every invertible setting forces the value of S at the matched label.
    for a in inv:
        for b in inv:
            ab = a^b
            if ab not in inv:
                continue
            for c in inv:
                ac,bc,abc = a^c,b^c,ab^c
                if ac not in inv or bc not in inv or abc not in inv:
                    continue
                candidates += 1
                r = (0,a,b,ab,c,ac,bc,abc)
                s = [inv[r[i]] for i in H]
                if (s[1]^s[2]==s[3] and s[1]^s[4]==s[5] and
                    s[2]^s[4]==s[6] and s[3]^s[4]==s[7]):
                    assert not (a or b or c)
                    solutions += 1
                if len(set(r)) == 8:
                    spaces.add(tuple(sorted(r)))
    assert solutions == 1
    # For every effective 3-flat whose inverse is also affine check that
    # some nonzero scalar matrix entry combination is linear on the flat.
    effective = nonlinear = 0
    for xs in spaces:
        ys = {inv[x] for x in xs}
        if any(u^v not in ys for u,v in combinations(ys,2)):
            continue
        effective += 1
        span = {0}
        for u,v in combinations(xs,2):
            w = inv[u]^inv[v]^inv[u^v]
            span |= {z^w for z in span}
        assert len(span)<8
        nonlinear += int(len(span)>1)
    if d == 3:
        assert nonlinear>0
    print(f"{d}x{d} matrices: {candidates} everywhere-invertible R; {solutions} matched to inversion; "
          f"{effective} effective 3-flats with affine inverse image ({nonlinear} nonlinear label maps)")

def check_twelve():
    # Field bits encode 1, omega in F4, omega^2=omega+1.
    def mul(a,b):
        a0,a1 = a & 1, a >> 1
        b0,b1 = b & 1, b >> 1
        return ((a0*b1 ^ a1*b0 ^ a1*b1)<<1) | (a0*b0 ^ a1*b1)

    def M(x,q,reverse=False):
        t,z = x >> 2, x & 3
        v,u = q >> 2, q & 3
        scale = 1 ^ ((3 if reverse else 2)*t)
        return (v<<2) | (mul(scale,u)^z*v)

    def H(x,reverse=False):
        t,z = x >> 2, x & 3
        scale = 1 ^ ((2 if reverse else 3)*t)
        return (t<<2) | mul(scale,z)

    lab = range(8)
    for x in lab:
        assert H(H(x),True)==x
        for q in lab:
            assert M(H(x),M(x,q),True)==q
    # Over F2 a line block has exactly one nonzero output difference.
    cardinalities = [len({H(x^u)^H(x) for x in lab}) for u in range(1,8)]
    assert cardinalities == [2,2,2,4,4,4,4]
    vals = [sign(parity(p & M(x,q)) ^ parity(b & H(x)))
            for b,x,q,p in product(lab, repeat=4)]
    expected = [sign(parity(s & M(y,r,True)) ^ parity(c & H(y,True)))
                for y,c,s,r in product(lab, repeat=4)]
    k = 1
    while k<len(vals):
        for i in range(0,len(vals),2*k):
            for j in range(i,i+k):
                a,b = vals[j],vals[j+k]
                vals[j], vals[j+k] = a+b,a-b
        k *= 2
    assert vals == [64*v for v in expected]
    print("12 bits: all 4096 Walsh coefficients match; derivative image sizes",cardinalities)

if __name__ == '__main__':
    check_twelve()
    check_affinity()
    check_formulas()
    for d in (1,2,3):
        check_inversion(d)
