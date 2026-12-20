"""Rational points on a circle and exact piecewise linear ramps."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_phase_action import bill


def points():
    for n in range(-8, 9):
        yield F(1-n*n, 1+n*n), F(2*n, 1+n*n)
    yield F(-1), F(0)


def ramp(t, b):
    return t+b*min(t, 1-t)


class TimingCircleTest(TestCase):
    def test_pair_action(self):
        for a in (F(1, 2), F(1, 128)):
            for pair in points():
                for n in (2, 3, 12):
                    grid = [F(i, n) for i in range(n+1)]
                    action = sum(bill([(t, ramp(t, a*x)) for t in grid]) for x in pair)
                    self.assertLessEqual(action, 2+a*a)
                    self.assertEqual(action == 2+a*a, n % 2 == 0)

    def test_scan_inverse(self):
        for x, y in points():
            a = F(1, 16)
            def sample(t):
                return ramp(t, a*x)-t+t*(ramp(t, a*y)-t)
            e, l = sample(F(1, 3)), sample(F(2, 3))
            self.assertEqual((3*(2*e-l)/a, 9*(l-e)/a), (x, y))
