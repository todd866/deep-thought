from fractions import Fraction as F
from math import prod
import unittest

from models.observer_entropy import levels, bit_bounds, encode, decode


class WaveRecords(unittest.TestCase):
    def test_all_small_records(self):
        for m in range(3):
            size = prod(levels(m))
            for code in range(size):
                self.assertEqual(encode(m, decode(m, code)), code)
            with self.assertRaises(ValueError):
                decode(m, size)

    def test_error_and_cost(self):
        for m in range(30):
            eps = F(1, 4**m)
            for x in (-1, F(1, 7), 0, 1):
                prefix = (x,)*(m+1)
                y = decode(m, encode(m, prefix))
                self.assertTrue(all(abs(x-z)/4**i <= eps/(3*(m+1))
                                    for i, z in enumerate(y)))
            lower, upper = bit_bounds(m)
            self.assertEqual(2**lower, prod(4**i for i in range(m)))
            self.assertLess(2**(upper-1), prod(levels(m)))
            self.assertLessEqual(prod(levels(m)), 2**upper)
