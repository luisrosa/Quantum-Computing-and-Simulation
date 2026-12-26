"""Regression check for an affine event measured on the two-qubit plus state.

Run from the repository root with assertions enabled. Each helper should
use one event for all ordered pairs of
terms. The valid event is that the low bit is zero. Its mass is one half.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path('code/controlled_contraction').resolve()))
from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_rerepresentation import gaussian_sum_mass
from controlled_collective import WorkLedger, _overlap
from controlled_hybrid import GSum

TERMS = tuple(BoundaryKernel(2, support=(Affine(1, bit),), kappa=F(1, 2))
              for bit in (0, 1))
EVENT = (Affine(1, 0),)
STATE = GSum(2, TERMS)

class AffineEvent(unittest.TestCase):
    def test_reference(self):
        self.assertEqual([STATE.value(i) for i in range(4)], [F(1,2)] * 4)
        self.assertEqual(gaussian_sum_mass(TERMS), 1)
        self.assertEqual(sum(STATE.value(i)**2 for i in (0,2)), F(1,2))

    def test_mass(self):
        for container in (tuple, list, iter):
            with self.subTest(container=container.__name__):
                self.assertEqual(gaussian_sum_mass(TERMS, equations=container(EVENT)), F(1,2))

    def test_overlap(self):
        for container in (tuple, list, iter):
            with self.subTest(container=container.__name__):
                self.assertEqual(_overlap(STATE, STATE, WorkLedger(), container(EVENT)), F(1,2))

if __name__ == '__main__':
    unittest.main(verbosity=2)
