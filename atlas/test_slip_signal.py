"""Integer reversible pulse and exact reach checks on even rings."""
from fractions import Fraction as F
from itertools import product
import unittest

from atlas.test_slip_helpers import crossing


def step(x):
    return [(x[i-1][0]+a+x[(i+1) % len(x)][0]+b, a)
            for i, (a, b) in enumerate(x)]


def back(x):
    return [(b, a-x[i-1][1]-b-x[(i+1) % len(x)][1])
            for i, (a, b) in enumerate(x)]


def pulse(n, seed):
    return [(int(i == seed), 0) for i in range(2*n)]


class Signal(unittest.TestCase):
    def test_inverses(self):
        for values in product(range(-1, 2), repeat=8):
            state = list(zip(values[::2], values[1::2]))
            self.assertEqual(back(step(state)), state)
            self.assertEqual(step(back(state)), state)

    def test_reach(self):
        for n in (2, 3, 4, 8, 16):
            for seed in range(2*n):
                x = pulse(n, seed)
                for d in range(2*n+1):
                    hits = {i for i, (a, _) in enumerate(x) if a > 0}
                    self.assertEqual(hits, {(seed+k) % (2*n) for k in range(-d, d+1)})
                    self.assertEqual(len(hits), min(2*d+1, 2*n))
                    x = step(x)

    def test_snapshot(self):
        for n in (2, 8, 32):
            _, tie, other = crossing(n, 1, 4)
            gains = other[:1]+[tie]+other[1:]
            self.assertTrue(all(g > 0 for g in gains))
            x = pulse(n, 1)
            for d in range(n+1):
                outside = sum(g for g, (a, _) in zip(gains, x) if a == 0)
                self.assertEqual(outside == 0, d == n)
                c = F(1, 192)
                if outside < c:
                    self.assertLessEqual((c-outside)**2, 2*d*sum(g*g for g in other))
                x = step(x)
