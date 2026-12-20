"""Exact Fraction checks for phase capacity on the rational unit circle."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_twin_edge import apply


def point(t):
    t = F(t)
    den = 1 + t * t
    return (1 - t * t) / den, 2 * t / den


POINTS = tuple(point(t) for t in range(-16, 17)) + ((F(-1), F(0)),)


def columns(n):
    dense = tuple(F(1 if i == 0 else 2) for i in range(n))
    return tuple(
        tuple(F(1 if i == j else 0) for i in range(n)) for j in range(n)
    ) + (tuple(F(1) for _ in range(n)), dense)


def state(n, x, y):
    x, y = F(x), F(y)
    dense = columns(n)[-1]
    x_act = (F(2) + x) / 12
    y_act = (F(2) + y) / 12
    ordinary = tuple(F(1) - x_act - dense[i] * y_act for i in range(n))
    return ordinary + (x_act, y_act)


def inverse_after_quarter(act, n):
    x_act, y_act = act[n], act[n + 1]
    x, y = 12 * x_act - 2, 12 * y_act - 2
    return state(n, y, -x)


class PhaseCapacityTest(TestCase):
    def test_rational_unit_circle(self):
        for n in range(3, 9):
            cols = columns(n)
            states = [state(n, x, y) for x, y in POINTS]
            self.assertEqual(len(set(states)), len(POINTS))
            probes = [act[n] for act in states]
            self.assertLess(len(set(probes)), len(probes))
            for (x, y), act in zip(POINTS, states):
                self.assertEqual(x*x + y*y, 1)
                self.assertTrue(all(v > F(0) for v in act))
                self.assertEqual(apply(cols, act), tuple(F(1) for _ in range(n)))
                rot = state(n, -y, x)
                self.assertNotEqual(rot, act)
                self.assertEqual(apply(cols, rot), apply(cols, act))
                self.assertEqual(inverse_after_quarter(rot, n), act)
