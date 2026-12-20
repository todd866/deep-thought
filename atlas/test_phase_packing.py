"""Exact signed levels and adversarial rounding of adaptive transcripts."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase


class PhasePackingTest(TestCase):
    def test_full_range(self):
        for d in range(1, 10):
            q = 2**d-1
            vals = sorted(F(sum(s*2**i for i, s in enumerate(signs)), q)
                          for signs in product((-1, 1), repeat=d))
            self.assertEqual(vals, [F(2*j-q, q) for j in range(q+1)])
            self.assertEqual(vals[1]-vals[0], F(2, q))

    def test_adaptive_collision(self):
        for b, d in ((1, 3), (2, 2), (3, 2)):
            q = 2**d-1
            reports = set()
            for word in product(range(q+1), repeat=b):
                y = []
                for digit in word:
                    x = F(2*digit-q, q)
                    if sum(y) > 0:
                        x = -x
                    index = min(q-1, (x+1)*q//2)
                    y.append(F(2*index+1-q, q))
                    self.assertLessEqual(abs(x-y[-1]), F(1, q))
                reports.add(tuple(y))
            self.assertLessEqual(len(reports), q**b)
            self.assertLess(len(reports), (q+1)**b)
