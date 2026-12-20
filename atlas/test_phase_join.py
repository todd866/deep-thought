"""All subset sizes at both thresholds, with independent binary matrix ranks."""
from collections import Counter
from unittest import TestCase

from atlas.test_phase_cube import masks
from atlas.test_phase_sphere import rank


def coordinates(q, star):
    def edge(i, j):
        if i < 5 and j < 5:
            return 4 in (i, j) if star else (i < 2 <= j < 4)
        if i < 5:
            return True
        return (i-5)//2 != (j-5)//2

    n = 5+2*q
    return [tuple(2 if i == j else 0 if edge(min(i, j), max(i, j)) else -2
                  for j in range(n)) for i in range(n)]


def reduced_betti(family, degree):
    layer = [s for s in family if len(s) == degree+1]
    return len(layer)-rank(layer)-rank(s for s in family if len(s) == degree+2)


class PhaseJoinTest(TestCase):
    def test_all_regimes(self):
        for q in range(4):
            for d in (1, 1.5, 2, 3):
                a, b = [masks(coordinates(q, star), d) for star in (False, True)]
                self.assertEqual(Counter(map(len, a)), Counter(map(len, b)))
                if 1 < d <= 2:
                    self.assertEqual(len(a), 10*3**q)
                    self.assertEqual(reduced_betti(a, q+1), 1)
                    self.assertEqual(reduced_betti(a, q), 1)
                    self.assertEqual(reduced_betti(b, 0), 0)
                    self.assertTrue(all(reduced_betti(b, k) == 0 for k in range(1, q+2)))
                else:
                    self.assertEqual(a, b)
