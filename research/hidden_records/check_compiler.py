"""Compare the compiler, exact witnesses and overlap estimator to explicit matrices."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

import check_fibers as small
from check_graph import span

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code" / "controlled_contraction"))
from controlled_output_law import compile_fiber_law
from record_test import invisible_basis, matrix_entry, pair_loss, test_record


def anf(q):
    """Möbius transform on the two hidden and two endpoint bits."""
    coeff = [q[mask >> 2][mask % 4] for mask in range(16)]
    for i in range(4):
        for mask in range(16):
            if mask >> i & 1:
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    return frozenset(i for i, bit in enumerate(coeff) if bit)


def check_witness(got, q, rows, original, tagged):
    w = got.witness
    if got.unchanged_state:
        assert w is None
        return
    if got.terminal_tv:
        (z,) = w.addresses
        assert w.twist is None and original[z][z] > tagged[z][z]
        assert w.gap_squared == Fraction(original[z][z]-tagged[z][z], small.TOTAL)**2
        return

    z, other = w.addresses
    assert w.twist in span(rows)
    assert z != other and original[z][z] and original[other][other]
    # Check that the one supplied character changes the relative phase.
    def amplitude(address, twist):
        return sum((-1)**(q[address][k] ^ small.dot(k, twist)) for k in small.POINTS)

    assert amplitude(z, 0) * amplitude(other, 0) == -amplitude(z, w.twist) * amplitude(other, w.twist)
    # Explicitly apply the reversible fanout followed by the Hadamard.
    diff = z ^ other
    pivot = diff & -diff
    def fanout(x):
        return x ^ (diff ^ pivot) if x & pivot else x

    def probability(matrix):
        pair = [i for i in small.POINTS if (fanout(i) ^ fanout(z)) in (0, pivot)]
        assert set(pair) == {z, other}
        return Fraction(sum(matrix[i][j] for i, j in product(pair, repeat=2)), 2*small.TOTAL)

    assert w.gap_squared == (probability(original)-probability(tagged))**2
    assert w.gap_squared >= Fraction(original[z][z] * original[other][other], 4*small.TOTAL**2)


def check_loss(law, rows, original, tagged):
    mean = Fraction(0)
    for i, j in product(small.POINTS, repeat=2):
        assert matrix_entry(law, rows, i, j, assume_balanced=True) == Fraction(tagged[i][j], small.TOTAL)
        if original[i][j]:
            loss = pair_loss(law, rows, i, j, assume_balanced=True)
            assert loss == 0 or Fraction(1, 2) <= loss <= Fraction(3, 2)
            mean += Fraction(original[i][i]*original[j][j], small.TOTAL**2) * loss
    overlap = sum(original[i][j]*tagged[j][i] for i, j in product(small.POINTS, repeat=2))
    assert mean == 1-Fraction(overlap, small.TOTAL**2)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    cases = laws = states = fixed = 0
    for a, b, c in product(range(16), range(16), range(8)):
        q = small.phase(a, b, c)
        if not small.balanced(q):
            continue
        original = small.reduced_matrix(q, ())
        law = compile_fiber_law(2, 2, anf(q))
        polars = {small.polar(row, 1, 2) for i, row in enumerate(q) if original[i][i]}
        invisible = {v for v in small.POINTS if small.reduced_matrix(q, (v,)) == original}
        if len(polars) == 1:
            fixed += 1
            safe = invisible_basis(law, assume_balanced=True)
            assert span(safe) == invisible and small.reduced_matrix(q, safe) == original
        for rows in small.ROWS:
            if len(polars) == 1:
                candidate = invisible_basis(law, rows, assume_balanced=True)
                assert span(candidate) == invisible.intersection(span(rows))
            got = test_record(law, rows, assume_balanced=True)
            tagged = small.reduced_matrix(q, rows)
            tv = Fraction(sum(abs(x-y) for x, y in zip(
                small.diagonal(original), small.diagonal(tagged))), 2*small.TOTAL)
            assert got.terminal_tv == tv
            assert (got.terminal_tv == 0) == (span(rows) <= span(got.allowed_basis))
            assert got.unchanged_state == (original == tagged)
            check_witness(got, q, rows, original, tagged)
            check_loss(law, rows, original, tagged)
            cases += 1
            laws += tv == 0
            states += got.unchanged_state
    assert (cases, laws, states) == (1400, 1304, 380)
    print(f'Record test agreed with direct matrices on {cases} cases ({laws} laws, {states} states preserved).')

    print(f'Largest joint row spaces verified on {fixed} inputs with constant active polarization.')
    print(f'Verified {cases-states} separating experiments, {16*cases} matrix entries and {cases} loss means.')

    # The full-rank quadratic switches pairings with the endpoint z.
    # At z=0 the pairs are 12,34. At z=1 they are 13,24. Each single
    # twist contributes sign +1, but twisting both 1 and 2 flips z=0.
    law = compile_fiber_law(4, 1, frozenset((3, 12, 19, 28, 21, 26)))
    try:
        invisible_basis(law, assume_balanced=True)
    except ValueError:
        pass
    else:
        raise AssertionError("variable polarization was accepted")
    for rows in ((1,), (2,), (1, 2), (3,), (3, 3, 0)):
        got = test_record(law, rows, assume_balanced=True)
        assert got.terminal_tv == 0 and got.unchanged_state == (rows in ((1,), (2,)))

        if len(rows) == 2:
            assert got.witness.twist == 3 and got.witness.gap_squared == Fraction(1, 16)

    # Varying quadratic response on the endpoints. The single twist
    # on the second hidden bit contributes (-1)^(z1*z2).
    law = compile_fiber_law(2, 2, frozenset((3, 13)))
    assert test_record(law, [1], assume_balanced=True).unchanged_state
    assert not test_record(law, [2], assume_balanced=True).unchanged_state
    try:
        test_record(law, [1])
    except ValueError:
        pass
    else:
        raise AssertionError("missing balance acknowledgement was accepted")
    # Endpoint-only phase must affect off-diagonal entries.
    minus = compile_fiber_law(0, 1, frozenset((1,)))
    assert matrix_entry(minus, (), 0, 1, assume_balanced=True) == Fraction(-1, 2)
    delta = compile_fiber_law(1, 1, frozenset((3,)))
    try:
        pair_loss(delta, [1], 0, 1, assume_balanced=True)
    except ValueError:
        pass
    else:
        raise AssertionError("inactive address was accepted")
    print("Variable polarization, pair-only change, quadratic endpoint sign and input checks passed.")

    # Large balanced case with no enumerated addresses or twists. On each
    # hidden pair x,y a phase xy+xz_i makes the twist on x harmless, and
    # the twist on y produces the visible relative sign (-1)^z_i.
    r = 48
    d = 2*r
    phase = frozenset(m for i in range(r) for m in
                      ((3 << (2*i)), (1 << (2*i)) | (1 << (d+i))))
    law = compile_fiber_law(d, r, phase, max_core_defect=0)
    even = [1 << (2*i) for i in range(r)]
    odd = [2 << (2*i) for i in range(r)]
    assert sorted(invisible_basis(law, assume_balanced=True)) == even
    quiet = test_record(law, even, assume_balanced=True)
    loud = test_record(law, odd, assume_balanced=True)
    assert quiet.terminal_tv == loud.terminal_tv == 0
    assert quiet.unchanged_state and not loud.unchanged_state
    assert len(quiet.allowed_basis) == len(loud.allowed_basis) == d
    assert loud.witness.gap_squared == Fraction(1, 1 << (2*r))
    print(f'{d} hidden bits and {r} outputs. Both rank-{r} registers preserve the law, only the first preserves the state.')


if __name__ == '__main__':
    main()
