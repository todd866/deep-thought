"""Numerical trajectory checks of the internally triggered observation law."""
from cmath import exp
from math import tau
import unittest


def rate(x):
    return 1 + sum(abs(a)**2 for a in x)


def evolve(x, t):
    return [a * exp(1j*tau*k*rate(x)*t/len(x)) for k, a in enumerate(x)]


def view(x, j):
    return sum(a * exp(1j*tau*k*j/len(x)) for k, a in enumerate(x))


class ClockTest(unittest.TestCase):
    def test_hidden_speed_and_phase(self):
        x = [1, 2, 0, 1]
        y = [a+1 for a in x]
        z = [a-1+1j for a in x]
        self.assertNotAlmostEqual(rate(x), rate(y))
        self.assertAlmostEqual(rate(x), rate(z))
        for m in range(-4, 5):
            for u in (x, y, z):
                pos = evolve(u, m/rate(u))
                self.assertAlmostEqual((pos[1]/u[1])**4, 1)
                for j in range(4):
                    if (j+m) % 4:
                        self.assertAlmostEqual(view(pos, j), view(x, (j+m) % 4))
        for j in range(4):
            self.assertNotAlmostEqual(view(evolve(x, 0.5/rate(x)), j),
                                      view(evolve(z, 0.5/rate(z)), j))

    def test_missing_clock_point(self):
        x = [1, 2, 0, 1]
        y = [a-2 for a in x]
        self.assertEqual(rate(x), rate(y))
        self.assertEqual(sum(y), sum(x)-len(x)*x[1])
        self.assertEqual(y[1], 0)
        for j in (1, 2, 3):
            self.assertAlmostEqual(view(x, j), view(y, j))
