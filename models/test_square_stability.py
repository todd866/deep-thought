"""Exact arithmetic checks for the imperfect veto."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .test_square_hidden import code
    from .test_square_spin import spin
    from .test_square_veto import marginal
else:
    from test_square_hidden import code
    from test_square_spin import spin
    from test_square_veto import marginal


def inner(a, b):
    return sum(a[k]*b.get(k, 0) for k in a)


class Stability(unittest.TestCase):
    def test_root_certificate(self):
        e, q = F(1, 10000), 1-F(1, 10**8)
        c = 1-q*q+3*e*e/2
        l, hroot, z = F(459, 10**6), F(265, 10**6), F(1, 10)
        self.assertGreater(l*l, 6*c)
        self.assertGreater(hroot*hroot, 2*c)
        self.assertGreater((F(1, 8)-e)*z*z, 4*l*z+6*c+4*hroot)
        self.assertLess((1+(2*z+e+4*hroot)**2)/2, F(521, 1000))

    def test_nonzero_overlap(self):
        for k in range(1, 9):
            p = {word: (i*k+3*i*i)%11-5
                 for i, word in enumerate(product(range(2), repeat=4))}
            def overlap(mask):
                return inner(marginal(p, mask), marginal(spin(p), mask))
            self.assertEqual(sum(overlap(i) for i in (7, 11, 13, 14)), 2*overlap(15))

    def test_bias(self):
        for bias in range(11):
            def reduction(sign, mask):
                # Two orthogonal components, each with four amplitudes.
                parts = [marginal({x[:4]: v for x, v in code(sign).items()
                                   if (x[0] ^ x[1]) == bit}, mask) for bit in (0, 1)]
                a, b = parts
                entries = {k: (10+bias)*a[k]+(10-bias)*b[k] for k in a.keys() | b.keys()}
                return {k: v for k, v in entries.items() if v}
            for mask in range(16):
                a, b = reduction(1, mask), reduction(-1, mask)
                if mask.bit_count() <= 2:
                    self.assertEqual(a, b)
                if mask in (7, 11, 13, 15):
                    self.assertEqual(inner(a, b), 0)
                if mask == 14:
                    signal = sum((-1)**sum(x)*(a.get((x, y), 0)-b.get((x, y), 0))
                                 for x, y in a.keys() | b.keys() if x == y)
                    self.assertEqual(F(signal, 160), F(bias, 10))
                if mask == 15:
                    self.assertEqual(F(inner(a, a), 80**2), (1+F(bias, 10)**2)/2)
