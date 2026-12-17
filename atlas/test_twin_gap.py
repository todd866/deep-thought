"""Checks at the physical angle seam and along a separatrix."""
from math import atan, cos, exp, pi, sin, sqrt
import unittest


class TwinGap(unittest.TestCase):
    def test_actual_network(self):
        for a, b in [(0.2, 2*pi-0.2), (-0.31, 0.31), (1.3, 1.3)]:
            q = [a, b, 2.1, 0.7]
            k, w = 0.12, 0.51
            def force(x, y):
                return -sin(x) + k*sum(sin(p-x) for p in q) + w*sin(y-x)
            h = 2*sin((a-b)/2)
            acc = force(a, b)-force(b, a)
            r = sqrt(1+len(q)*k+2*w)
            self.assertLessEqual(abs(acc), r*r*abs(h)+1e-14)
            for v in [-2, 0.1, 1.7]:
                d = (r*h)**2+v*v
                rate = 2*r*r*h*cos((a-b)/2)*v+2*v*acc
                self.assertGreaterEqual(rate, -2*r*d-1e-14)

    def test_isolated_sharp_limit(self):
        # One separatrix orbit and one inverted equilibrium. L=1.
        for t in [0, 1, 3, 7, 12]:
            u = exp(-t)
            a, b, v = pi-4*atan(u), pi, 4*u/(1+u*u)
            d = (2*sin((a-b)/2))**2+v*v
            self.assertAlmostEqual(exp(2*t)*d, 32/(1+u*u)**2, places=8)
            self.assertGreaterEqual(d, 8*exp(-2*t))
