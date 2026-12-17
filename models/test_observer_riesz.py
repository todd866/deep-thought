"""Exact signed-frequency enumeration for the phase-list argument."""
from itertools import product
import unittest


class Riesz(unittest.TestCase):
    def test_resonances(self):
        for d in range(2,19):
            n = 2**(d+2)
            targets = {s*2**j % n for j in range(d) for s in (-1,1)}
            for parity in (0,1):
                frequencies = [2**j for j in range(parity,d,2)]
                self.assertLess(4*sum(frequencies), n)
                for signs in product((-1,0,1),repeat=len(frequencies)):
                    total = sum(s*f for s,f in zip(signs,frequencies)) % n
                    size = sum(map(abs, signs))
                    self.assertEqual(total == 0, size == 0)
                    self.assertEqual(total in targets, size == 1)

    def test_fourth_moment(self):
        # Laurent coefficients of 2i F are integers. Its fourth power
        # has constant term 16 E[F^4], including all frequency collisions.
        for d in range(2,7):
            for a in product((-1,0,2),repeat=d):
                poly = {s*2**j:s*x for j,x in enumerate(a) for s in (-1,1)}
                square = {}
                for k,x in poly.items():
                    for j,y in poly.items():
                        square[k+j] = square.get(k+j,0)+x*y
                moment = sum(x*square[-k] for k,x in square.items())
                self.assertLessEqual(moment,48*sum(x*x for x in a)**2)
