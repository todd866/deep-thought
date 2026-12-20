"""Cross-check the actual streaming reset against the suffix formula."""
import unittest
from fractions import Fraction
from itertools import product


def read(history, retention, reset=None):
    state = 0
    for tick, x in enumerate(history):
        state = (0 if tick == reset else retention) * state + x
    return state


class TestLagBand(unittest.TestCase):
    def test_fixed_and_timed(self):
        for k in range(1, 5):
            for u in product((-1, Fraction(1, 3), 1), repeat=k):
                for m in (0, 2, 8):
                    history = [v for x in u for v in (-x, 0, x)] + [0] * (2*m)
                    for i, x in enumerate(u):
                        self.assertEqual(read(history, 1, 3*i+2), x)
                    for j in range(-8, 9):
                        self.assertLessEqual(abs(read(history, Fraction(j, 8))),
                                             Fraction(k, m+1))
