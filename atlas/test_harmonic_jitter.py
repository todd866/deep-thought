"""Enumerate all common aliases from individual harmonic zero sets."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
import unittest


def aliases(survivors):
    h = min(survivors)
    return {Q(i, h) for i in range(h)
            if all(i*k % h == 0 for k in survivors)}


def drift(taps, keep, n):
    sets = list(combinations(taps, keep))
    g = max(gcd(*s) for s in sets)
    # Distance between any pair in the proposed code, modulo every alias.
    shifts = set().union(*(aliases(s) for s in sets))
    worst = min(abs((Q(i, n*g)-t+Q(1, 2)) % 1-Q(1, 2))
                for t in shifts for i in range(1, n))
    return worst/2


class HarmonicJitter(unittest.TestCase):
    def test_all_triples(self):
        for taps in combinations(range(1, 10), 3):
            for keep in (1, 2, 3):
                g = max(gcd(*s) for s in combinations(taps, keep))
                for n in (2, 3, 5, 8):
                    self.assertEqual(drift(taps, keep, n), Q(1, 2*n*g))

    def test_six_channels(self):
        for keep in range(2, 7):
            self.assertEqual(drift((2, 3, 5, 7, 11, 13), keep, 2), Q(1, 4))
            self.assertEqual(drift((3, 5, 7, 11, 13, 32), keep, 2), Q(1, 4))
            self.assertEqual(drift((1, 2, 4, 8, 16, 32), keep, 2), Q(1, 4*2**(6-keep)))

    def test_joint(self):
        taps = (6, 10, 15)
        self.assertEqual(aliases(taps), {0})
        self.assertEqual(sorted(len(aliases(s)) for s in combinations(taps, 2)), [2, 3, 5])
        self.assertEqual(drift(taps, 2, 2), Q(1, 20))
