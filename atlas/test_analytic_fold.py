"""Illustrations using stable tanh instead of its exponential quotient."""
import math
import unittest


class TestAnalyticFold(unittest.TestCase):
    def test_scale(self):
        for k in (2, 10, 100, 1000):
            for i in range(-1000,1001):
                t = math.pi*i/1000
                x = math.sin(t)
                v = math.tanh(k*x)
                y = x*x*v
                self.assertLessEqual(abs(abs(y)-x*x),2/k**2)
                dy = math.cos(t)*(2*x*v+k*x*x*(1-v*v))
                self.assertLessEqual(abs(dy),4)
            self.assertGreaterEqual(math.tanh(k),0.5)
