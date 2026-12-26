"""Scope check for Definition 2.1 and Theorem 6.1 in M1.

For the identity endpoint every kernel translation is zero. A nonidentity
productive sign reversal need not preserve endpoints. The existing verifier
checks endpoint preservation.
"""
from pathlib import Path
from itertools import product
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path('code/affine_cancellation').resolve()))
from cancellation import AffineCertificate, extract_real_history, apply_sequence

h = extract_real_history(2, [('H',0),('H',1),('CZ',0,1)],initial=0)
assert h.kernel.dimension==0 and h.endpoint_rows==(1,2)
assert h.phase.monomials=={3}
tau=lambda a,b: (a^b,b)
for a,b in product(range(2),repeat=2):
    x,y=tau(a,b)
    assert tau(x,y)==(a,b)
    assert (x,y)==(a,b) if b==0 else a*b != x*y
print('Balanced. Two fixed points. Sign reverses at both moved points.')
try:
    apply_sequence(h,[AffineCertificate((2,0))])
except ValueError as e:
    assert 'A*M != 0' in str(e)
    print('Correctly rejected:',e)
else:
    raise AssertionError('Endpoint check missing')
