"""Reversible twin-edge redistribution at the all-high target (exact rationals)."""
from fractions import Fraction as Q
import unittest

from atlas.test_twin_edge import apply, channels

SAMPLES = tuple(Q(i, 32) for i in range(33))



def activations(m, t, compensate_units=True):
    msq = Q(m * m)
    broad = t * Q(m - 1) / msq
    joint = (Q(1) - t) / m
    unit = Q(1) - t * Q(m - 2) / msq if compensate_units else Q(1)
    return (broad, broad, joint) + (unit,) * (m - 1)


def predicted(m):
    ordinary = Q(1) + Q(1, m)
    twin = Q(m - 1, m)
    return (twin, twin) + (ordinary,) * (m - 1)


def decode(y):
    return tuple(int(v > Q(1, 2)) for v in y)


class SilentArc(unittest.TestCase):
    def test_reversible_redistribution(self):
        self.assertEqual(len(set(SAMPLES)), 33)
        for m in range(3, 9):
            cols = channels(m)
            want = predicted(m)
            target = (Q(1),) * (m + 1)
            self.assertEqual(len({activations(m, t) for t in SAMPLES}), 33)
            for t in SAMPLES:
                w = activations(m, t)
                self.assertTrue(all(x >= Q(0) for x in w))
                y = apply(cols, w)
                self.assertEqual(y, want)
                self.assertEqual(decode(y), target)
                if t > Q(0):
                    leak = apply(cols, activations(m, t, compensate_units=False))
                    self.assertEqual(decode(leak), target)
                    self.assertEqual(leak[:2], want[:2])
                    drift = t * Q(m - 2, m * m)
                    self.assertEqual(leak[2:], tuple(x + drift for x in want[2:]))
