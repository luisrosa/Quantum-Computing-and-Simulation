"""Seeded checks of the cofactor identity, sparse dictionary bound and bias."""
from itertools import combinations
from math import comb
import numpy as np


def cofactors(V):
    """One column for each (d+1)-subset, including columns that vanish."""
    d, n = V.shape
    columns = []
    for subset in combinations(range(n), d+1):
        z = np.zeros(n, dtype=complex)
        for k, j in enumerate(subset):
            rest = subset[:k] + subset[k+1:]
            z[j] = (-1)**(d+k) * np.linalg.det(V[:, rest])
        columns.append(z)
    return np.column_stack(columns) if columns else np.empty((n, 0), complex)


def check_frames():
    rng = np.random.default_rng(82173)

    def draw(*shape):
        return rng.normal(size=shape) + 1j*rng.normal(size=shape)

    count = active = 0
    for n in range(1, 9):
        for d in range(n+1):
            for trial in range(8):
                Q = np.linalg.qr(draw(n, n))[0] if trial else np.eye(n)
                V = Q[:d]
                Z = cofactors(V)
                np.testing.assert_allclose(V @ Z, 0, atol=1e-12)
                np.testing.assert_allclose(Z @ Z.conj().T,
                                           np.eye(n)-V.conj().T @ V, atol=1e-12)
                h, w = 19, 5
                c, W = draw(h), draw(w, n)
                c /= np.linalg.norm(c)
                W /= np.linalg.norm(W)
                J = trial % 3
                # The dictionary consists of all scaled coordinate vectors.
                G = np.zeros((h, w, n), complex)
                for i in range(w):
                    for j in range(n):
                        G[rng.choice(h, J, replace=False), i, j] = draw(J)
                target = c[:, None, None]*W[None, :, :]
                # Choose the best fit with this row space, to reduce slack.
                T = (target-G) @ V.conj().T @ V
                R = target-G-T
                dist2 = np.sum(np.sort(abs(c)**2)[::-1][J*(d+1):])
                tail = np.sum(np.linalg.svd(W, compute_uv=False)[d:]**2)
                assert np.linalg.norm(R)**2 + 1e-12 >= dist2 * tail
                lhs = np.sum(abs(R @ Z)**2, axis=0)
                rhs = dist2 * abs(W @ Z)**2
                assert np.all(lhs + 1e-12 >= rhs)
                count += 1
                active += int(tail * dist2 > 1e-12)
    print(f"Complex frames and dictionary tests: {count} ({active} positive bounds)")


def check_bias():
    assert sum((-1)**comb(x.bit_count(), 3) for x in range(32)) == 12
    # Evaluate the edge-dependent part directly for every graph through 4 vertices.
    count = 0
    for m in range(1, 5):
        edges = [(1 << a) | (1 << b) for a, b in combinations(range(m), 2)]
        for graph in range(1 << len(edges)):
            chosen = [e for j, e in enumerate(edges) if graph >> j & 1]
            independent = total = 0
            for x in range(1 << m):
                independent += int(all((x & e) != e for e in chosen))
                for t in range(1 << len(chosen)):
                    total += (-1)**sum((x & e) == e for j, e in enumerate(chosen)
                                       if t >> j & 1)
            assert total == independent * (1 << len(chosen))
            count += 1
    print(f"Bias identity: all {count} labelled graphs of orders 1 through 4")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_frames()
    check_bias()
