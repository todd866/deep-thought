"""Independent finite checks, with site values divided by n."""
from cmath import exp
from math import pi, tau
import unittest


def kernel(n, t, j):
    return sum(exp(1j*tau*k*(t+j)/n) for k in range(n))/n


class Readout(unittest.TestCase):
    def test_all_sites_visited(self):
        for n in (2, 3, 5, 8, 11):
            for t in range(-n, 2*n):
                for j in range(n):
                    self.assertAlmostEqual(abs(kernel(n, t, j)), int((t+j) % n == 0))

    def test_same_half_tick_different_sensitivity(self):
        for n in (3, 5, 11, 51, 101):
            self.assertAlmostEqual(abs(kernel(n, 0.5, (n-1)//2)), 1/n)
            self.assertGreater(abs(kernel(n, 0.5, 0)), 2/pi)
