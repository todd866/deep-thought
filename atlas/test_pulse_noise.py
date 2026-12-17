"""Exact interval checks for the three-site oscillator in SCALAR_RESPONSE."""
from fractions import Fraction as Q
from math import factorial
import unittest


def cosine(k, t):
    """Alternating series bracket for cos(sqrt(k)*t)."""
    x = k*t*t
    assert 0 <= x <= 1
    lo = sum((-x)**j / factorial(2*j) for j in range(6))
    return lo, lo + x**6/factorial(12)


def intensity(a, b, t):
    low, high = cosine(a, t)
    other_low, other_high = cosine(b, t)
    s, r = (low-other_high)/3, (high-other_low)/3
    return (0 if s <= 0 <= r else min(s*s, r*r)), max(s*s, r*r)


class PulseNoise(unittest.TestCase):
    def test_two_windows(self):
        for t in (Q(1, 20), Q(1, 10)):
            p, q = intensity(1, 4, t)
            m, n = intensity(5, 2, t)
            lo, hi = p-n, q-m
            radius = (5*t*t)**4/150
            self.assertLessEqual(t**6/12-radius, lo)
            self.assertLessEqual(hi, t**6/12+radius)
            self.assertGreater(lo, 0)
            if t == Q(1, 20):
                self.assertLess(hi, Q(2, 10**8))
            else:
                self.assertGreater(lo, Q(2, 10**8))

    def test_geometric_majorant(self):
        ratio = Q(4, 9*10)
        self.assertLess(2*Q(128, factorial(8))/(1-ratio), Q(1, 150))

    def test_mixed_probe(self):
        t = Q(1, 20)
        def amplitude(k, l):
            a, b = cosine(k, t)
            c, d = cosine(l, t)
            return (a-d)/3, (b-c)/3

        def sample(k, l):
            lo, hi = amplitude(2, Q(7, 2))
            x, y = amplitude(k, l)
            u, v = (4*lo+3*x)/5, (4*hi+3*y)/5
            self.assertGreater(u*v, 0)
            return min(u*u, v*v), max(u*u, v*v)

        p, q = sample(1, 4)
        m, n = sample(5, 2)
        self.assertGreater(p-n, Q(12, 10**7))
        self.assertLess(q-m, Q(16, 10**7))
        self.assertEqual(Q(7, 5)**2 + Q(1, 5)**2, 2)

        # Enclose the positive root of z² - |B|z - A². All factors
        # below are positive, so endpoint multiplication preserves order.
        x0, x1 = amplitude(2, Q(7, 2))
        p0, p1 = amplitude(1, 4)
        m0, m1 = amplitude(2, 5)
        self.assertTrue(0 < m0 <= m1 < p0 <= p1 and 0 < x0 <= x1)
        a0, a1 = x0*(p0+m0), x1*(p1+m1)
        b0, b1 = p0**2-m1**2, p1**2-m0**2
        lower = (q-m)/Q(960, 1000)
        upper = (p-n)/Q(959, 1000)
        self.assertLess(lower**2-b0*lower-a0**2, 0)
        self.assertGreater(upper**2-b1*upper-a1**2, 0)

    def test_delayed_start_can_write_wrong_sign(self):
        # At t=2 the omitted tail decreases from j=12 onward even at x=20.
        def late(k):
            x = 4*k
            assert 0 <= x <= 20
            lo = sum(Q((-x)**j, factorial(2*j)) for j in range(12))
            return lo, lo + Q(x**12, factorial(24))

        # Upper bound for X < 0, lower bound for P > 0.
        x_hi = (late(2)[1] - late(Q(7, 2))[0])/3
        p_lo = (late(1)[0] - late(4)[1])/3
        self.assertLess(x_hi, 0)
        self.assertGreater(p_lo, 0)
        self.assertLess(Q(48, 25)*x_hi*p_lo, -Q(6, 1000))

        # For the three-sensor decoder either sign of the difference
        # works. Check the other network too at the same delayed time.
        m_hi = (late(2)[1] - late(5)[0])/3
        self.assertLess(m_hi, 0)
        self.assertGreater(Q(48, 25)*x_hi*m_hi, 4*Q(1, 8000000))
