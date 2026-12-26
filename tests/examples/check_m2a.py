"""Check when the exact prefix changes M2A's stopping decision.

Run with Python 3.10+ from the root of the repository.
No third-party packages required.
The script prints JSON and does not change the checkout.

After Example 6.4's x, y, z, append L_1,...,L_m and R_1,...,R_m, each
weighted (1/3, 2/3). Add y L_1 + sum_i L_i (R_i + R_{i+1}) to the Boolean
phase, with R_{m+1}=0. Fix b=64, m=99 and epsilon=1/1024.

The direct suffix and full trellis in the specified order reach resource
caps. A cap yields no answer. Processing x exactly permits a certificate
for zero within epsilon. A different order gives a cheap exact answer.
"""

from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
root = Path.cwd()
if not (root / 'code/weighted_quadratic/prefix_suffix.py').is_file():
    raise SystemExit('Run this from the root of Quantum-Computing-and-Simulation.')
if not __debug__:
    raise SystemExit('Run Python with assertions enabled.')
sys.path[:0] = [str(root / 'code' / d)
                for d in ('controlled_contraction', 'weighted_quadratic')]

from controlled_cubic import Affine
from controlled_trellis import WeightedGaussianChart, evaluate_chart, reorder_blocks
from prefix_suffix import ResourceLimit, evaluate_cut


def instance(m, b):
    # Positions 0, 1 and 2 are x, y and z. A monomial is the mask of its bits.
    n = 3 + 2 * m
    phase = {3, 5, 10}  # xy + xz + y L_1
    for i in range(m):
        for j in (i, i + 1):
            if j < m:
                phase.add((1 << (3 + i)) | (1 << (3 + m + j)))
    fair = (F(1, 2), F(1, 2))
    biased = (F(1, 3), F(2, 3))
    tables = ((1, 1 - F(1, 1 << b)), fair, fair) + (biased,) * (2 * m)
    return WeightedGaussianChart((1,) * n, frozenset(phase),
                                 (Affine(6, 1),), tables, 1 << b)


def direct_value(m):
    """Evaluate independently by a two-state transfer over successive L bits.

    The equation y + z = 1 makes the scaled x sum equal 1. Summing y,z
    contributes 1/2 if L_1=0 and 0 if L_1=1. Averaging R_i contributes
    1 for L_i=L_{i-1} and -1/3 otherwise, taking L_0=0. The states are the
    partial signed masses at L_i=0 and L_i=1, including the L_i weights.
    """
    a, b = F(1, 6), F(0)
    for _ in range(1, m):
        a, b = (a - b / 3) / 3, 2 * (b - a / 3) / 3
    return a + b


def main():
    m, b, epsilon = 99, 64, F(1, 1024)
    chart = instance(m, b)
    caps = dict(max_frontier_states=65536, max_transitions=1000000)
    options = dict(**caps, max_suffix_states=65536, regime='full')
    try:
        evaluate_cut(chart, 0, epsilon, **options)
    except ResourceLimit as exc:
        rejection = str(exc)
        assert 'conditioning cap' in rejection
    else:
        raise AssertionError('Expected conditioning cap at cut zero')

    original = evaluate_chart(chart, **caps)
    assert original['status'] == 'unresolved'
    assert original['reason'] == 'frontier_state_cap'
    assert original['work']['max_width'] == m

    hybrid = evaluate_cut(chart, 1, epsilon, **options)
    assert hybrid.stats['prefix_transitions'] == 2
    assert hybrid.stats['suffix_calls'] == 1
    certificate = hybrid.certificate
    assert certificate['mass_bound'] == '1'
    assert certificate['suffix_precision'] == 10
    row, = certificate['suffix_certificates']
    assert row['method'] == 'cross-cut smallness'
    assert row['minor_rank'] == row['threshold'] == m
    assert hybrid.value == 0 and not hybrid.exact
    assert hybrid.error_bound == epsilon

    # Keep x,y,z first, then interleave R_1,L_1,...,R_m,L_m.
    order = (0, 1, 2) + tuple(j for i in range(m) for j in (3 + m + i, 3 + i))
    reordered = evaluate_chart(reorder_blocks(chart, order), **caps)
    expected = direct_value(m)
    assert reordered['status'] == 'exact' and reordered['value'] == expected
    assert reordered['work']['max_width'] == 1
    assert reordered['work']['candidate_transitions_inspected'] == 798
    assert 0 < abs(expected) < hybrid.error_bound

    print(json.dumps({
        'bits': chart.n, 'b': b, 'm': m, 'epsilon': str(epsilon),
        'limits': options, 'cut_zero': rejection,
        'full_trellis': {'reason': original['reason'],
                         'width': original['work']['max_width']},
        'cut_one': {'prefix_transitions': hybrid.stats['prefix_transitions'],
                    'estimate': 0, 'error_bound': str(hybrid.error_bound),
                    'certificate': certificate},
        'interleaved_trellis': {
            'width': reordered['work']['max_width'],
            'transitions': reordered['work']['candidate_transitions_inspected'],
            'value': str(reordered['value']), 'approximate_value': float(expected),
            'agrees_with_independent_recurrence': True},
    }, indent=2))


if __name__ == '__main__':
    main()
