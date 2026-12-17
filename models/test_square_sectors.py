"""Exact small-matrix checks for AB parity dephasing."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .test_square_veto import marginal
else:
    from test_square_veto import marginal


def dephase(matrix, mask):
    def parity(bits):
        return sum(v for i, v in enumerate(bits) if mask & (1 << i)) % 2
    return {k: v for k, v in matrix.items() if parity(k[0]) == parity(k[1]) and v}


def curve(d):
    return (1+(1-d)**2)/2


class Parity(unittest.TestCase):
    def test_sector_relabelling(self):
        for g in (0, 1):
            state = {(a, a ^ g, c, d): 1+3*a-2*c+d
                     for a, c, d in product(range(2), repeat=3)}
            left = marginal(state, 13)
            right = marginal(state, 14)
            def align(key):
                return tuple((v[0] ^ g, *v[1:]) for v in key)
            self.assertEqual(left, {align(k): v for k, v in right.items()})

    def test_dephasing_commutes_with_discard(self):
        for k in range(5):
            state = {x: (j*j+k*j+2) % 7-3
                     for j, x in enumerate(product(range(2), repeat=4))}
            matrix = marginal(state, 15)
            projected = dephase(matrix, 3)
            self.assertGreater(sum(v*v for v in matrix.values()),
                               sum(v*v for v in projected.values()))
            blocks = [{x: v for x, v in state.items() if x[0] ^ x[1] == g}
                      for g in (0, 1)]
            for mask in (13, 14):
                expected = dephase(marginal(state, mask), 1)
                a, b = [marginal(block, mask) for block in blocks]
                self.assertEqual(expected, {key: a[key]+b[key] for key in a.keys() | b.keys()
                                            if a[key]+b[key]})

    def test_bounds(self):
        self.assertEqual(curve(F(2, 5)), F(17, 25))
        for i, j in product(range(21), repeat=2):
            d, other = F(i, 20), F(j, 20)
            self.assertLessEqual(abs(curve(d)-curve(other)), abs(d-other))
            if d <= other:
                b = other/2
                self.assertLessEqual((1-b)**2+b*b, curve(d))
