"""Exact signs, including zero imaginary coordinates and small magnitudes."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase


def channel(radii):
    n = len(radii)
    delta = min([F(1)] + [r for r in radii if r])
    weights = [delta*2**i/(2**n*r) if r else F(0) for i, r in enumerate(radii)]
    return weights, delta/2**n


class PhaseFeedbackTest(TestCase):
    def test_all_signs(self):
        for n in range(1, 6):
            for radii in product((F(0), F(3, 5), F(1)), repeat=n):
                weights, error = channel(radii)
                self.assertLess(sum(weights), 1)
                choices = [(-r, r) if r else (r,) for r in radii]
                readings = sorted(sum(w*y for w, y in zip(weights, ys))
                                  for ys in product(*choices))
                if not any(radii):
                    self.assertEqual(readings, [0])
                    continue
                gap = min(y-x for x, y in zip(readings, readings[1:]))
                i = next(j for j, r in enumerate(radii) if r)
                self.assertEqual(gap, 2*error*2**i)

    def test_near_axis(self):
        for k in (2, 100, 10000):
            r = F(2*k, 1+k*k)
            self.assertEqual(r*r + F(k*k-1, 1+k*k)**2, 1)
            weights, error = channel([r, F(1)])
            self.assertEqual(error, r/4)
            self.assertEqual(weights, [F(1, 4), r/2])
