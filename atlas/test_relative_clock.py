"""Trajectory and negative controls for a clock with no stored initial mode."""
from cmath import exp
from math import sqrt, tau
import unittest

from atlas.test_return_clock import evolve, rate, view


def trigger(x, t, a):
    y = evolve(x, t)
    ratio = y[a+1]/y[a]
    return (ratio/abs(ratio))**len(x)


class RelativeClockTest(unittest.TestCase):
    def compare(self, x, y, a):
        self.assertAlmostEqual(rate(x), rate(y))
        for m in range(-3, 4):
            t = m/rate(x)
            for u in (x, y):
                self.assertAlmostEqual(trigger(u, t, a), 1)
                self.assertAlmostEqual(trigger(u, t+0.5/rate(x), a), -1)
            for j in range(len(x)):
                if (j+m) % len(x):
                    self.assertAlmostEqual(view(evolve(x, t), j), view(evolve(y, t), j))

    def test_two_distinct_states(self):
        self.compare([-6, 1, 2], [-4, 3, 4], 1)

    def test_nonconstant_equal_pair(self):
        x = [2, 1, 1]
        for k in range(24):
            c = (4*exp(1j*tau*k/24)-4)/3
            self.compare(x, [v+c for v in x], 1)

    def test_timestamps_without_sites(self):
        x, y = [1, 2], [sqrt(2.5)]*2
        self.assertAlmostEqual(rate(x), rate(y))
        for k in range(5):
            self.assertAlmostEqual(trigger(x, k/6, 0), trigger(y, k/6, 0))
        self.assertNotAlmostEqual(view(x, 1), view(y, 1))
