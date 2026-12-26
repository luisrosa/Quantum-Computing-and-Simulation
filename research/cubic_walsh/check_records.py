"""M6. Check the local measurement laws, decoding and hidden registers. Python 3.10+ and NumPy. No network. Do not use -O."""
from itertools import combinations
import numpy as np


def walsh(v, bits):
    """Unnormalized Walsh transform on the specified low-to-high bit positions."""
    f = v.copy()
    for i in bits:
        w = 1 << i
        blocks = f.reshape(-1, 2, w)
        a = blocks[:, 0, :].copy()
        b = blocks[:, 1, :]
        blocks[:, 0, :] = a + b
        blocks[:, 1, :] = a - b
    return f


def phase(x, edges):
    p = np.zeros_like(x)
    for triple in edges:
        mask = sum(1 << i for i in triple)
        p ^= ((x & mask) == mask)
    return p


def parity(x):
    y = x.copy()
    for j in (16, 8, 4, 2, 1):
        y ^= y >> j
    return y & 1


def norm(v):
    # For the complex tests all intermediate integer components and norm sums
    # remain strictly below 2**53, so the operations here are exact.
    return v.real*v.real + v.imag*v.imag


def full_block():
    # m=3, path edges 01,12. Permute group bits to the front.
    edges = [e for j in (0, 5, 10) for e in combinations(range(j, j+5), 3)]
    edges += [(15, 16, 18), (16, 17, 19)]
    colors = [[i, i+5, i+10] for i in range(5)]
    colors[0] += [15, 17]
    colors[1] += [16]
    colors[2] += [18, 19]
    r = 20
    assert sorted(sum(colors, [])) == list(range(r))
    assert all(len(set(e).intersection(c)) <= 1 for c in colors for e in edges)
    x = np.arange(1 << r, dtype=np.int64)
    p = phase(x, edges)
    b = 0x513AB
    f = 1 - 2*(p ^ parity(b & x))
    for color in colors:
        wt = walsh(f, color)
        allowed = np.ones(len(x), dtype=bool)
        # These derivatives use only Z outcomes outside the selected color.
        for i in color:
            expected = ((b >> i) & 1) ^ p ^ p[x ^ (1 << i)]
            allowed &= ((x >> i) & 1) == expected
        assert np.array_equal(wt * wt, allowed.astype(np.int64) << (2*len(color)))
    for s in (0, 1, 0x3968, (1 << r)-1):
        wt = walsh((1-2*parity(s & x))*f*(1-2*p), range(r))
        assert wt[b ^ s] == 1 << r and np.count_nonzero(wt) == 1
    print("M6 path on three vertices, r=20, fixed b,h slice.")
    print("All 5 X/Z settings match on 1,048,576 outcomes each. Four syndromes decode exactly.")


def check_syndrome():
    rng = np.random.default_rng(126)
    tested = 0
    for r in range(3, 9):
        d = 1 << r
        x = np.arange(d)
        p = phase(x, [(i, i+1, i+2) for i in range(r-2)])
        for _ in range(25):
            b = int(rng.integers(d))
            v = rng.integers(-5, 6, d) + 1j*rng.integers(-5, 6, d)
            w = norm(walsh((1-2*p)*v, range(r)))[x ^ b]
            assert w.sum() == d*norm(v).sum()
            for c in [[i] for i in range(r)] + [list(range(i, r, 3)) for i in range(3)]:
                mask = sum(1 << i for i in c)
                fail = np.zeros(d, dtype=bool)
                for i in c:
                    fail |= (((x ^ b) >> i) & 1) != (p ^ p[x ^ (1 << i)])
                # Joint failure event of the class vs marginal of full syndrome.
                assert d*norm(walsh(v, c))[fail].sum() == (1 << len(c))*w[(x & mask) != 0].sum()
                tested += 1
            h = w[w > 0]/w.sum()
            e = sum(w[((x >> i) & 1) == 1].sum() for i in range(r))/(r*w.sum())
            assert -np.log2(h.max()) <= -h @ np.log2(h) + 1e-10
            assert -h @ np.log2(h) <= -r*(e*np.log2(e)+(1-e)*np.log2(1-e)) + 1e-10
    print(f"{tested} single-site or color event identities on random complex vectors. Entropy checks passed.")


def tags():
    # Small cubic example with the same a,b,h dependence, not an expander test.
    r = 4
    d = 1 << r
    x = np.arange(2*d*d)
    a, b, h = x % d, x//d % d, x//(d*d)
    p = phase(a, [(0, 1, 2), (1, 2, 3)])
    f0 = p ^ parity(a & b) ^ (h & (((b & 3) == 3) ^ ((b & 12) == 12)))
    # Same tag, orthogonal tags, a phase character and nonorthogonal complex tags.
    v = np.arange(d)
    catalogs = [np.ones((d, 1), dtype=int), np.eye(d, dtype=int),
                (1-2*parity(v & 3))[:, None],
                np.column_stack((np.ones(d), (1j)**(v % 4)))]
    count = 0
    for j, tag in enumerate(catalogs):
        for shift in range(d):
            f = f0 ^ parity(b & shift)
            size = 2*r+1
            states = [c[b]*(1-2*f) for c in tag.T]
            mass = sum(norm(walsh(u*(1-2*f0), range(size))) for u in states)
            q = sum(norm(walsh(c, range(r))) for c in tag.T)[v ^ shift]
            assert np.array_equal(mass[d*v], q*(2*d)**2)
            assert mass.sum() == mass[d*v].sum()
            if j == 0:
                assert mass[d*shift] == mass.sum()
            if j == 1:
                assert np.all(mass[d*v]*d == mass.sum())
            if j == 2:
                assert mass[d*(shift ^ 3)] == mass.sum()
            for i in range(r):
                m = sum(norm(walsh(u, [i])) for u in states)
                expect = ((a ^ b) >> i & 1) == (p ^ p[x ^ (1 << i)])
                assert np.array_equal(m, expect.astype(int)*4*norm(tag[0]).sum())
            count += 1
    print(f"{count} tagged shift preparations. Recovery, dephasing, phase offsets and local laws match.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    full_block()
    check_syndrome()
    tags()
