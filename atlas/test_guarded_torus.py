"""Exact distances, including non-real phases, and calibrated expectations."""
from fractions import Fraction as Q
from itertools import combinations
from unittest import TestCase

from atlas.test_balanced_torus import encode, squared
from atlas.test_many_signs import channel

ONE = (Q(1), Q(0))
NEG = (Q(-1), Q(0))


def slots(z, r):
    if len(z) == 1:
        side = 2**(r+1)-1
        return [ONE]*(1+side) + z + [ONE]*(side-1)
    half = len(z)//2
    return [ONE] + slots(z[:half], r) + slots(z[half:], r)


class GuardedTorus(TestCase):
    def test_chords(self):
        for n in (1, 2, 4, 8):
            for r in range(4):
                z = [(Q(3, 5), Q(4, 5)), NEG] * n
                w = [(Q(0), Q(-1)), ONE] * n
                a, b = slots(z[:n], r), slots(w[:n], r)
                self.assertEqual(len(a), 4*n*2**r-1)
                gap = sum(squared(z[i], w[i]) for i in range(n))
                self.assertEqual(sum(map(squared, a, b)), gap)
                for incoming in (Q(0), Q(2, 3)):
                    self.assertEqual(squared(encode(a, incoming), encode(b, incoming)), gap/4**(r+1))

    def test_unbiased_simplex(self):
        for n in (2, 4, 8):
            for r in (1, 2, 3):
                R = 1 + Q(n, 2**r-1)
                points = [encode(slots([NEG if j == i else ONE for j in range(n)], r))
                          for i in range(n)]
                totals = list(map(sum, zip(*points)))
                reports = [[2**r*x - t/(R-1) for x, t in zip(p, totals)] for p in points]
                for i, j in combinations(range(n), 2):
                    self.assertEqual(squared(points[i], points[j]), Q(2, 4**r))
                    self.assertEqual(squared(reports[i], reports[j]), 2)
                for i, p in enumerate(points):
                    mean = [sum(channel(R, n, j, i)*x for j, x in enumerate(col))
                            for col in zip(*reports)]
                    self.assertEqual(mean, p)
