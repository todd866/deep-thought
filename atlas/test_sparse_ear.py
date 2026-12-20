"""Finite checks of the physical sensor, triangular inversion and cancellation."""
from cmath import exp
from math import pi
from unittest import TestCase

from atlas.test_clock_precision import state
from atlas.test_return_clock import evolve


def tone(t, j):
    return exp(1j*pi*t/4**j)


def hear(x, t):
    return sum(a*tone(t, j) for j, a in enumerate(x))


class SparseEarTest(TestCase):
    def test_raw_and_normalised(self):
        d = 0.25
        z = [exp(1j*j) for j in range(9)]
        for s in (0, 1, 4, 16, 64, 256, 1024):
            t = 2*s/(6+2*d*d)
            raw = sum(evolve([2**-j*a for a in state(d, v)], t)[1]
                      for j, v in enumerate(z))
            expected = hear([2**-j*v for j, v in enumerate(z)], s)
            self.assertAlmostEqual(raw, (1-d)*exp(1j*pi*t/2)*expected)

    def test_finite_inversion(self):
        x = [2**-j*exp(1j*j) for j in range(11)]
        y = [0j]*len(x)
        for k in reversed(range(len(x))):
            t = 4**k
            change = hear(x, t) - hear(x, 0)
            tail = sum(y[j]*(tone(t, j)-1) for j in range(k+1, len(x)))
            y[k] = (tail-change)/2
        for a, b in zip(x, y):
            self.assertAlmostEqual(a, b)

    def test_same_start_and_delayed_separation(self):
        for k in range(8):
            a = 2**-k
            for t in (0, 0.1, 1, 4**k):
                gap = abs(a*(tone(t, k)-tone(t, k+1)))
                self.assertLessEqual(gap, a*3*pi*t/(4*4**k)+1e-14)
            self.assertGreater(gap, a)
