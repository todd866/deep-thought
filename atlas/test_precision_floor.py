"""Exact Laurent coefficients and numerical cross-checks for alternating cosine grids."""
from fractions import Fraction as Q
from math import comb, cos, pi, sqrt
import unittest


def gap(m, degree):
    # Average difference of cos(theta)^degree over the two rotated m-gons.
    return Q(2*sum(comb(degree, j) for j in range(degree+1)
                   if (degree-2*j) % (2*m) == m), 2**degree)


def speeds(m, width, parity):
    center = sqrt(4-width**2/8)
    return sorted(center+width/2*cos((2*j+parity)*pi/m) for j in range(m))


class PrecisionFloor(unittest.TestCase):
    def test_first_difference(self):
        for m in range(3, 81):
            self.assertTrue(all(gap(m, d) == 0 for d in range(m)))
            self.assertEqual(gap(m, m), Q(4, 2**m))

    def test_transport_and_energy(self):
        for m in range(3, 81):
            for width in (0.01, 0.25, 1):
                x, y = (speeds(m, width, p) for p in range(2))
                for law in (x, y):
                    self.assertGreater(min(law), 0)
                    self.assertLess(max(law), 2+width/2)
                    self.assertAlmostEqual(sum(v*v for v in law)/m, 4)
                self.assertAlmostEqual(sum(abs(a-b) for a, b in zip(x, y)), width)
                self.assertAlmostEqual(sum((a-b)**2 for a, b in zip(x, y))/m,
                                       width**2/2*(1-cos(pi/m))/2)
