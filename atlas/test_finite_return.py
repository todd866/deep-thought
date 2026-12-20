"""Exact grid checks for gain, reachable words and decoding radius."""
from fractions import Fraction as Q
from itertools import product
from unittest import TestCase


class FiniteReturn(TestCase):
    def test_words(self):
        for b in range(1, 6):
            m = 2**b - 1
            for d in (1, 2):
                states = {tuple(Q(2*j-m, m) for j in word)
                          for word in product(range(m+1), repeat=d)}
                self.assertEqual(len(states), 2**(b*d))
                self.assertLess(m**d, len(states))
                self.assertTrue(all(max(map(abs, v)) <= 1 for v in states))

    def test_exact_gain(self):
        for b in range(1, 6):
            m = 2**b - 1
            for eps in (Q(0), Q(1, 4), Q(9, 10)):
                for bit in range(b):
                    values = [(1-eps)*(1 if j & (1 << bit) else -1) for j in range(m+1)]
                    slopes = [abs(a-z)*m/2 for a, z in zip(values, values[1:])]
                    self.assertEqual(max(slopes), (1-eps)*m)
                    self.assertEqual((1+max(slopes)/(1-eps))**2, 2**(2*b))

    def test_open_radius_is_essential(self):
        for b in range(1, 7):
            m = 2**b - 1
            gap = Q(1, m)
            for j in range(m):
                left, right = Q(2*j-m, m), Q(2*j+2-m, m)
                for x in (left + gap/2, right - gap/2):
                    self.assertEqual(sum(abs(x-y) < gap for y in (left, right)), 1)
                mid = (left+right)/2
                self.assertEqual([abs(mid-y) for y in (left, right)], [gap, gap])
