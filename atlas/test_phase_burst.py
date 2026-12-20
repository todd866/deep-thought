"""Compare pairs of exact periodic solutions at every block boundary."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

from atlas.test_phase_probe import solve


class BurstTest(TestCase):
    def test_all_pairs(self):
        for m in range(1, 6):
            orbits = {w: solve(w) for w in product((False, True), repeat=m)}
            for (w, a), (v, b) in combinations(orbits.items(), 2):
                for n in range(m):
                    gap = max(abs(a[i]-b[i]) for i in (3*n-1, 3*n))
                    self.assertGreater(gap, 0)
                    if w[n] != v[n]:
                        self.assertGreaterEqual(gap, F(2, 25))
                    else:
                        self.assertLessEqual(gap, F(1, 100))
                        radius = min(min((i-n) % m, (n-i) % m)
                                     for i in range(m) if w[i] != v[i])
                        self.assertLessEqual(gap, F(1, 16)**(radius-1))
