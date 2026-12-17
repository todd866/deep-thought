"""Rational enclosures for the two common frequencies of PairedLoop."""
from fractions import Fraction as Q
import unittest


class PhaseReturn(unittest.TestCase):
    def test_periodic_imitation(self):
        q = Q(10415, 7873)
        radius = Q(5, 10**9)
        self.assertLess((q-radius)**2, Q(7, 4))
        self.assertGreater((q+radius)**2, Q(7, 4))
        self.assertEqual(1000*radius, Q(5, 10**6))
        self.assertEqual(q.denominator, 7873)

    def test_three_samples(self):
        # Offsets 0, h, 2h where h = sqrt(7)/2 - 1.
        lo, hi = Q(322, 1000), Q(323, 1000)
        self.assertLess((1+lo)**2, Q(7, 4))
        self.assertGreater((1+hi)**2, Q(7, 4))
        self.assertLess(2*hi, 1)
        self.assertLess(max(hi, 1-2*lo), Q(36, 100))

    def test_sharp_detuning(self):
        # Exhaust the small band independently of the ladder.
        pairs = [(m, n) for m in range(1, 110) for n in range(1, 110)
                 if abs(3*n*n-2*m*m) == 1]
        self.assertEqual(pairs, [(1, 1), (11, 9), (109, 89)])
        m = n = 1
        for _ in range(24):
            self.assertEqual(3*n*n-2*m*m, 1)
            m, n = 5*m+6*n, 4*m+5*n

    def test_capture_against_integrated_rate(self):
        from math import atan, exp, sin, sqrt
        # k = 5/4 gives roots 1/2 and 2. Compute detuning directly.
        for m, n in [(1, 1), (11, 9), (109, 89)]:
            S = n*sqrt(3) + m*sqrt(2)
            delta = n*sqrt(3) - m*sqrt(2)
            def rate(theta):
                return delta - 1.25/S*sin(theta)
            for x in (0.6, 1, 1.8):
                theta = 2*atan(x)
                dt = S/100
                for _ in range(400):
                    a = rate(theta)
                    b = rate(theta + a*dt/2)
                    c = rate(theta + b*dt/2)
                    d = rate(theta + c*dt)
                    theta += dt*(a+2*b+2*c+d)/6
                w = (x-0.5)/(2-x)*exp(-3)
                self.assertAlmostEqual(theta, 2*atan((0.5+2*w)/(1+w)), places=8)
                self.assertTrue(2*atan(0.5) < theta < 2*atan(x))

    def test_lift_keeps_area_while_directions_merge(self):
        # At k=5/4, use e^(v*t/2)=2^j to compute without rounding.
        def state(j, r):
            f = Q(2)**j
            return f+r/f, f/2 + 2*r/f

        prev = None
        for j in (0, 1, 5, 20, 100):
            x, p = state(j, Q(1))
            y, q = state(j, Q(3))
            gap = q/y - p/x
            self.assertEqual(x*q - y*p, 3)
            self.assertEqual(gap*x*y, 3)
            self.assertGreater(gap, 0)
            if prev is not None:
                self.assertLess(gap, prev)
            prev = gap

    def test_travel_capture(self):
        from math import atan, exp
        # Independent trapezoidal sensor on a finite aperture.
        for r in (0.1, 1, 7):
            for t in (0, 0.25, 2, 10):
                v = 0.75
                def field(x):
                    return r*exp(-abs(x+v*t))
                self.assertEqual(field(-v*t), r)
                n = 4096
                z = (sum(field(i/n) for i in range(1, n))
                     + (field(0)+field(1))/2)/(n*(1-exp(-1)))
                w = r*exp(-v*t)
                self.assertAlmostEqual(z, w, places=7)
                self.assertAlmostEqual(2*atan((0.5+2*z)/(1+z)),
                                       2*atan((0.5+2*w)/(1+w)), places=7)
