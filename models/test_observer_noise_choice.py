"""Exact two-probe Bayes success for fresh uniform threshold noise."""
from fractions import Fraction as F
from itertools import product
import unittest


def success(first, after_quiet, after_fire):
    total = F(0)
    for quiet, second_quiet in product([False, True], repeat=2):
        second = after_quiet if quiet else after_fire
        def likelihood(x, radius, silent):
            q = max(F(0), F(radius-x, 2*radius))
            return q if silent else 1-q
        total += max(F(w, 17) * likelihood(x, first, quiet)
                     * likelihood(x, second, second_quiet)
                     for x, w in enumerate([2, 8, 7], 1))
    return total


class NoiseChoice(unittest.TestCase):
    def test_optima(self):
        radii = (1, 2, 3)
        fixed = max(success(r, s, s) for r, s in product(radii, repeat=2))
        adaptive = max(success(*p) for p in product(radii, repeat=3))
        self.assertEqual(fixed, F(5, 9))
        self.assertEqual(adaptive, success(3, 2, 3))
        self.assertEqual(adaptive - fixed, F(1, 102))
