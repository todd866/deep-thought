"""Exact exponent arithmetic and numerical averages on a three-cycle."""
from itertools import product
from math import sqrt, tau
from cmath import exp
from unittest import TestCase


def rate(m,g):
    return sum((m[i]-m[(i+1)%3])*g[i] for i in range(3))


class Frequency(TestCase):
    def test_cycle_gauge(self):
        for m in product(range(-3,4),repeat=3):
            g = (7,8,10)
            self.assertEqual(rate(m,g),rate(m,(0,1,3)))
            self.assertEqual(rate(m,(7,7,7)),0)
            self.assertEqual(rate((1,1,1),g),0)

    def test_average(self):
        g = (0,sqrt(2),sqrt(3))
        for m in product(range(-2,3),repeat=3):
            if len(set(m)) == 1:
                continue
            r = exp(1j*tau*rate(m,g))
            self.assertGreater(abs(1-r),1e-6)
            for n in (7,31,200):
                total = sum(r**k for k in range(n))
                self.assertLessEqual(abs(total)*abs(1-r),2+1e-10)

    def test_resonant_subgroup(self):
        # Distinct edge velocities, but an observable on two vertices is stationary.
        self.assertEqual(rate((1,0,2),(0,1,2)),0)
