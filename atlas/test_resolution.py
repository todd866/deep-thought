"""Exact finite checks of the sign-code construction."""
from fractions import Fraction
from itertools import combinations
from math import comb
import unittest


def cost(n):
    return n * (n + 1) * (2 * n + 1) // 6


class Resolution(unittest.TestCase):
    def test_greedy(self):
        for k in (1, 2):
            n = 8 * k
            masks = [sum(1 << i for i in bits) for j in range(k + 1)
                     for bits in combinations(range(n), j)]
            self.assertEqual(len(masks), sum(comb(n, j) for j in range(k + 1)))
            self.assertLessEqual(len(masks), 2 ** (6 * k))
            covered, centres = set(), []
            for word in range(1 << n):
                if word not in covered:
                    centres.append(word)
                    covered.update(word ^ mask for mask in masks)
            self.assertEqual(len(covered), 1 << n)
            self.assertGreaterEqual(len(centres), 2 ** (2 * k))
            h = min((a ^ b).bit_count() for a, b in combinations(centres, 2))
            self.assertGreater(h, k)
            self.assertGreater(h * (3 * n)**2, cost(n))

    def test_collective_example(self):
        n, radius = 8000, 24000  # noise radius one
        self.assertLess(cost(1199), radius**2)
        self.assertGreaterEqual(cost(1200), radius**2)
        a2 = Fraction(radius**2, cost(n))
        self.assertEqual(a2 * sum(i*i for i in range(1, n+1)), radius**2)
        self.assertLess(a2, 1)
        self.assertGreater((n//8 + 1) * a2, 1)
        self.assertEqual(n//4, 2000)
