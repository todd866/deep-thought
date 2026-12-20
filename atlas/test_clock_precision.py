"""Numerical controls using the original time evolution and sensor mask."""
from cmath import exp
from math import tau
import unittest

from atlas.test_return_clock import evolve, rate, view
from atlas.test_relative_clock import trigger


def state(d, z):
    return [z-1, (1-d)*z, (1+d)*z, z+1]


class Precision(unittest.TestCase):
    def test_shared_record(self):
        for d in (0.2, 0.01, 1e-6):
            for i in range(16):
                z = exp(1j*tau*i/16)
                x = state(d, z)
                self.assertAlmostEqual(rate(x), 7+2*d*d)
                for m in range(-4, 5):
                    t = m/(7+2*d*d)
                    self.assertAlmostEqual(trigger(x, t, 1), 1)
                    distances = [abs(view(evolve(x, t), j) - (exp(1j*tau*3*(m+j)/4)-1))
                                 for j in range(4) if (m+j) % 4]
                    self.assertAlmostEqual(max(distances), 2*d)

    def test_constant_bias_cancels(self):
        def change(x, bias):
            return (view(evolve(x, 1/rate(x)), 1)+bias) - (view(x, 1)+bias)
        for d in (0.2, 0.001):
            a, b = state(d, 1), state(d, -1)
            self.assertAlmostEqual(change(a, 20j), change(a, 0))
            self.assertNotAlmostEqual(change(a, 20j), change(b, -12))
