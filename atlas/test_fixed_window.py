"""Tests of the fixed-duration obstruction and the pairwise estimate."""
import unittest
from math import exp, cos, sin, sqrt, tan, atan


class FixedWindow(unittest.TestCase):
    def test_stationary_minority(self):
        for t in (.125, .5, 1., 3.):
            for n in (100, 1000, 10000):
                delta = 1/n
                p = 1-delta
                a = lambda x: 2*atan(tan(x*sqrt(delta/p))/sqrt(delta))
                c = 2-p+p*cos(a(t))
                v = p*delta*(1-cos(a(t)))**2
                dt = 1e-6
                self.assertAlmostEqual((a(t+dt)-a(t-dt))/(2*dt), c/sqrt(p), places=8)
                self.assertAlmostEqual(2/c, 1+p/delta*sin(t*sqrt(delta/p))**2)
                cap = min(4*t, 1/t)*(1+t*t-2/c)
                self.assertGreater(cap, 0)
                self.assertLessEqual(c, 2/(1+t*t) + 6*exp(t)/n)
                self.assertLessEqual(cap, 24*t*(1+t*t)**2*exp(t)/n)
                d = t*t/(1+t*t)
                if 6*exp(t)/n <= d:
                    self.assertGreaterEqual(v, d*d/n)
            self.assertAlmostEqual(v/delta/(2*t*t/(1+t*t))**2, 1, delta=.001)
            self.assertAlmostEqual(cap/delta/(min(4*t, 1/t)*t**4/3), 1, delta=.001)

    def test_bad_fraction(self):
        # Both slow and fast phases, using the exact worst-case interval
        # lengths for the phase envelope before the inverse-speed bound.
        from math import pi, floor
        for j in range(-60, 61):
            h = 10**(j/10)
            r = min(1, h)/8
            count = floor((16*h/15+r)/pi)
            self.assertLess((1+2*count)*r*15/(14*h), .25)

    def test_one_fast_block_fails_at_fixed_duration(self):
        # The exact observation cap stays large at t=1 even as V vanishes.
        for n in (8, 64, 512):
            e = 1/n
            a = 2*atan(tan(sqrt((1-e)/e))/sqrt(1-e))
            c = 2-e+e*cos(a)
            self.assertGreaterEqual(2-2/c, 1-1/(n-1))
            self.assertLessEqual(e*(1-e)*(1-cos(a))**2, 4/n)

    def test_identical_noisy_record(self):
        from math import ceil
        for t in (.125, 1., 3.):
            d = t*t/(1+t*t)
            for epsilon in (d, d/100, d/10000):
                n = ceil(6*exp(t)/epsilon)
                p = 1-1/n
                for j in range(101):
                    x = j*t/100
                    # Direct closed form, retaining the stationary block.
                    c = 2/(1+(n-1)*sin(x/sqrt(n-1))**2)
                    self.assertLessEqual(abs(c-2/(1+x*x)), epsilon)
                mobile_cos = 1+(c-2)/p
                variance = p*(1-mobile_cos)**2/n
                self.assertGreaterEqual(variance, d*d*epsilon/(12*exp(t)))
                midpoint = 1-d
                self.assertAlmostEqual(midpoint-(2/(1+t*t)-1), d)
                self.assertAlmostEqual(1-midpoint, d)

    def test_exact_stationary_threshold(self):
        # At T=1 the entire interval precedes the first turn for every n>=2.
        def error(n, t):
            m = n-1
            return 2/(1+m*sin(t/sqrt(m))**2) - 2/(1+t*t)

        for tolerance, first in ((.001, 168), (.002, 85)):
            self.assertTrue(all(error(n, 1) > tolerance for n in range(2, first)))
            self.assertLess(error(first, 1), tolerance)
        for n in (2, 3, 85, 167, 168, 16310):
            errors = [error(n, j/100) for j in range(101)]
            for a, b in zip(errors, errors[1:]):
                self.assertLessEqual(a, b+1e-14)

    def test_rational_threshold_certificate(self):
        # At t=1, m sin²(1/√m) = sinc²(1/√m).
        # Alternating Taylor bounds apply since 0 < 1/√m ≤ 1.
        from fractions import Fraction as F
        from math import factorial
        def enclosure(n, stationary=1):
            x2 = F(stationary, n-stationary)
            self.assertLessEqual(x2, 1)
            upper = sum((-x2)**k / factorial(2*k+1) for k in range(5))
            lower = upper - x2**5/factorial(11)
            self.assertGreater(lower, 0)
            return 2/(1+upper**2)-1, 2/(1+lower**2)-1

        for tolerance, first in ((F(1,1000), 168), (F(1,500), 85)):
            for n in range(2, first):
                self.assertGreater(enclosure(n)[0], tolerance)
            self.assertLess(enclosure(first)[1], tolerance)

        self.assertLess(enclosure(10000, 59)[1], F(1,1000))
        self.assertGreater(enclosure(10000, 60)[0], F(1,1000))
        self.assertEqual(enclosure(10000, 60), enclosure(500, 3))

    def test_stationary_fraction(self):
        for n, k in ((3, 2), (7, 3), (500, 3), (10000, 59)):
            ratio = (n-k)/k
            for t in (.01, .1, .3, .5):
                x = t/sqrt(ratio)
                a = 2*atan(sqrt(n/k)*tan(x))
                c = 1 + (k+(n-k)*cos(a))/n
                self.assertAlmostEqual(c, 2/(1+ratio*sin(x)**2))
                spread = (k*(2-c)**2+(n-k)*(cos(a)+1-c)**2)/n
                self.assertAlmostEqual(ratio*spread, (2-c)**2)
