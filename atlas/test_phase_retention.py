"""Check the visit radius against exact periodic orbits of the planar driver."""
from fractions import Fraction
from itertools import product
from unittest import TestCase

from atlas.test_phase_probe import solve


class RetentionTest(TestCase):
    def test_spliced_visits(self):
        for k in (1, 2, 3):
            targets = {w: solve(w) for w in product((False, True), repeat=3)}
            for pair in product(targets, repeat=2):
                word = tuple(w[i % len(w)] for w in pair for i in range(-k, k))
                orbit = solve(word)
                for n, w in enumerate(pair):
                    center = 3*k + 6*k*n
                    gap = max(abs(orbit[center+i] - targets[w][i]) for i in (-1, 0))
                    self.assertLessEqual(gap, Fraction(1, 8*63**k))
