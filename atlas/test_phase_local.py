"""Check the labelled counts and independent mod-two ranks from coordinates."""
from collections import Counter
from unittest import TestCase

from atlas.test_phase_cube import masks
from atlas.test_phase_join import reduced_betti


def coordinates(q, path):
    def edge(i, j):
        if i < 6 and j < 6:
            if path:
                return j == i+1
            return (i, j) in {(0, 5), (1, 2), (2, 3), (3, 4), (1, 4)}
        if i < 6:
            return True
        return (i-6)//2 != (j-6)//2

    n = 6+2*q
    return [tuple(2 if i == j else 0 if edge(min(i, j), max(i, j)) else -2
                  for j in range(n)) for i in range(n)]


class PhaseLocalTest(TestCase):
    def test_labelled_counts(self):
        for q in range(4):
            for d in (1, 1.5, 2, 3):
                a, b = [masks(coordinates(q, path), d) for path in (False, True)]
                self.assertEqual(Counter(map(len, a)), Counter(map(len, b)))
                for v in range(6+2*q):
                    def profile(family):
                        return Counter((len(s), tuple(x for x in s if x >= 6))
                                       for s in family if v in s)
                    self.assertEqual(profile(a), profile(b))
                if 1 < d <= 2:
                    self.assertEqual(len(a), 12*3**q)
                    self.assertEqual(reduced_betti(a, q+1), 1)
                    self.assertEqual(reduced_betti(b, q+1), 0)
                    self.assertIn((0, 5), a)
                    self.assertNotIn((0, 5), b)
                else:
                    self.assertEqual(a, b)
