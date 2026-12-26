"""M7. Hold fixed the left phase, right constant and both cubic parts.

Both eight-bit pairs have a unique identical register split, and absolute
overlap above 3/8. Only the first pair has the complete path promise.
The exact signed sums are evaluated directly from the defining double sum.
Run from the Quantum-Computing-and-Simulation root with python3 -B.
"""
from fractions import Fraction
from pathlib import Path
from itertools import product
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path('research/cubic_walsh').resolve()))
from hidden_layout import layouts, value
from path_readout import path_overlap

def left(x):
    a,b,c,u,v,w,h,k = [(x>>j)&1 for j in range(8)]
    # a,b,c here are a_0,a_1,a_2. The shift is (1,1,0).
    return a*b*c ^ ((a^1)*u) ^ ((b^1)*v) ^ c*w ^ h*k ^ h*v*u ^ k*(1^v)*w

def right(y):
    u,v,w,a,b,c,h,k = [(y>>j)&1 for j in range(8)]
    return (a^1)*(b^1)*c ^ ((a^1)*u) ^ ((b^1)*v) ^ c*w ^ h*k ^ k*v*u ^ h*(1^v)*w

def change(y):
    a,b = (y>>3)&1, (y>>4)&1
    return a ^ b ^ (a*b)

def anf(f):
    coeff = [f(x) for x in range(256)]
    for i in range(8):
        for mask in range(256):
            if mask & (1<<i):
                coeff[mask] ^= coeff[mask^(1<<i)]
    return {i for i,v in enumerate(coeff) if v}

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    f, g = anf(left), anf(right)
    other = anf(lambda y: right(y)^change(y))
    assert g ^ other == {8, 16, 24}
    assert value(g,0) == value(other,0) == 0
    original, altered = list(layouts(8,f,g)), list(layouts(8,f,other))
    assert len(original)==1 and original==altered
    assert original[0]['widths']==(3,3,2)
    parts = [0]*4
    for x,y in product(range(256),repeat=2):
        sign = (-1)**(left(x) ^ right(y) ^ ((x&y).bit_count()&1))
        parts[(y>>3)&3] += sign
    assert parts == [256, 896, 768, 896]
    plus = Fraction(sum(parts),4096)
    minus = Fraction(parts[0]-sum(parts[1:]),4096)
    assert plus==path_overlap(8,f,0)==Fraction(11,16)
    assert minus==Fraction(-9,16)
    assert sum((-1)**(left(x)^right(y)^change(y)^((x&y).bit_count()&1))
               for x,y in product(range(256),repeat=2)) == 4096*minus
    print('Same unique split:',original[0]['widths'])
    print('Original partial sums for 00,10,01,11:',parts)
    print('Original:',plus,'Changed:',minus)
