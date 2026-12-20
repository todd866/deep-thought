"""Independent exact checks from periodic solutions of the planar recurrence."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

from atlas.test_phase_probe import solve


class FractalTest(TestCase):
    def test_windows(self):
        for k in range(1, 4):
            words = product((False, True), repeat=2*k+1)
            seeds = {}
            for w in words:
                a = solve(w)
                seeds[w] = a[3*k-1], a[3*k]
            for (w, p), (v, q) in combinations(seeds.items(), 2):
                distance = max(abs(x-y) for x, y in zip(p, q))
                if w[:-1] == v[:-1]:
                    self.assertLessEqual(distance, F(1, 8*63**k))
                else:
                    self.assertGreaterEqual(distance, F(1, 300*129**k))
