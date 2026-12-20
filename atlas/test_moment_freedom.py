"""Exact prefix capacities and worst-case signed tails."""
from fractions import Fraction as Q
from math import prod
import unittest

from atlas.test_moment_corners import BASE as q, tail_scale


class MomentFreedom(unittest.TestCase):
    def test_prefix(self):
        for d in (1, 4, 8):
            h = Q(0)
            for j in range(d + 7):
                x = q**j
                self.assertEqual(h, prod(q**i - x for i in range(d)) / (1 - q**d))
                h += x * prod(q**i - x for i in range(d - 1))
                self.assertLess(h, tail_scale(d))

    def test_first_free_index(self):
        for d in (1, 4, 8):
            m = tail_scale(d)
            for r, offset in ((0, 0), (Q(9, 10), 0), (Q(99, 100), 1),
                              (Q(999999, 1000000), 4)):
                for j in range(d + 6):
                    h = prod(q**i - q**j for i in range(d)) / (1 - q**d)
                    for a in (r*m, -r*m):
                        fits = all(abs(a - s*(m-h)) <= h for s in (-1, 1))
                        self.assertEqual(fits, j >= d + offset, (d, r, j))
                        self.assertEqual(fits, abs(a) + 2*(m-h) <= m)
