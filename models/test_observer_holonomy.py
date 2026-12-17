"""Numerical and rational controls. Speed and phase budgets use units of π."""
from cmath import exp
from fractions import Fraction as F
from math import pi, sqrt, cos, sin
import unittest


def arc(x):
    if x >= 1:
        return 1.
    return x*x / (1+sqrt(1-x*x))


def loop(phi, t):
    a = 1-phi
    b = sqrt(phi*(2-phi))
    c, s = cos(pi*t), sin(pi*t)
    r = exp(-1j*a*pi*t)
    return (r*(c+1j*a*s), r*b*s), (r*(-s+a*a*s), r*b*(c-1j*a*s))


class Holonomy(unittest.TestCase):
    def test_horizontal(self):
        for phi in (0., .01, .25, .5, .75, 1.):
            for j in range(33):
                (z,w),(u,v) = loop(phi, j/32)
                self.assertAlmostEqual(abs(z)**2+abs(w)**2, 1.)
                self.assertAlmostEqual(z.conjugate()*u+w.conjugate()*v, 0.)
                self.assertAlmostEqual(abs(u)**2+abs(v)**2, phi*(2-phi))
            self.assertAlmostEqual(z, exp(1j*pi*phi))
            self.assertAlmostEqual(w, 0.)
            self.assertAlmostEqual(arc(sqrt(phi*(2-phi))), phi)

    def test_equal_spacing(self):
        for n in range(2, 15):
            for j in range(1, 20):
                x = j/20
                y = min(x, 1-x)/2
                self.assertLess(n*arc(x), (n-2)*arc(x)+arc(x-y)+arc(x+y))

    def test_inclusive_boundary(self):
        for n in range(1, 51):
            # φ = 1/n in each gap exactly reaches the antipode.
            phi = F(1,n)
            self.assertEqual(n*n*phi*(2-phi), 2*n-1)
        self.assertGreater(4*arc(3/4), 1)
        self.assertAlmostEqual(5*arc(3/5), 1)
        self.assertLess(6*arc(3/6), 1)
        self.assertLessEqual(10*arc(3/10), .5)
        self.assertGreater(9*arc(3/9), .5)


if __name__ == "__main__":
    unittest.main()
