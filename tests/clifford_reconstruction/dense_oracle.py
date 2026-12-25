"""Independent high-precision dense oracle, used only for small test circuits."""
import mpmath as mp


def number(q):
    return mp.mpf(q.numerator) / q.denominator


def pauli_matrix(p):
    dim = 1 << p.n
    a = mp.zeros(dim)
    phase = (-1)**p.sign * (1j)**((p.x & p.z).bit_count())
    for j in range(dim):
        a[j ^ p.x, j] = phase * (-1)**((p.z & j).bit_count())
    return a


def gate_matrix(n, gate):
    name, q = gate[:2]
    a = mp.zeros(1 << n)
    for j in range(1 << n):
        bit = (j >> q) & 1
        if name == "H":
            a[j & ~(1 << q), j] = 1 / mp.sqrt(2)
            a[j | (1 << q), j] = (-1)**bit / mp.sqrt(2)
        elif name in ("S", "SDG", "Z"):
            factor = {"S": mp.j, "SDG": -mp.j, "Z": -1}[name]
            a[j, j] = factor if bit else 1
        elif name == "X":
            a[j ^ (1 << q), j] = 1
        elif name == "CX":
            a[j ^ ((1 << gate[2]) if bit else 0), j] = 1
        elif name == "CZ":
            a[j, j] = (-1)**(bit * ((j >> gate[2]) & 1))
        elif name == "SWAP":
            other = (j >> gate[2]) & 1
            a[j ^ (((1 << q) | (1 << gate[2])) if bit != other else 0), j] = 1
    return a


def word_matrix(word):
    a = mp.eye(1 << word.n)
    for gate in word.gates:
        a = gate_matrix(word.n, gate) * a
    return mp.exp(mp.j * mp.pi * word.phase8 / 4) * a


def expectation(circuit, theta):
    dim = 1 << circuit.n
    v = mp.zeros(dim, 1)
    v[circuit.basis] = 1
    v = word_matrix(circuit.preparation) * v
    for block in circuit.blocks:
        for g in block:
            a = mp.pi * number(g.alpha_pi) + g.frequency * theta
            v = (mp.cos(a) * mp.eye(dim) - mp.j * mp.sin(a) * pauli_matrix(g.pauli)) * v
    v = word_matrix(circuit.final) * v
    return (v.transpose_conj() * pauli_matrix(circuit.observable) * v)[0].real


def exact_amplitude_number(a):
    if a.is_zero:
        return mp.mpc(0)
    return mp.power(2, mp.mpf(a.sqrt2_power) / 2) * mp.exp(mp.j * mp.pi * a.phase8 / 4)
