"""Exact finite-mode examples for the observable Taylor coefficients."""
from fractions import Fraction as Q
from math import factorial
import unittest

from atlas.test_echo_cancellation import moment, cancel


def visible(p):
    return range(1, int(1 / (2*p)) + 1, 2)


def jet(c, p):
    return tuple((-1)**(k//2)*moment(c, k)/factorial(k) for k in visible(p))


class JetTest(unittest.TestCase):
    def test_thresholds(self):
        for p, count in [(Q(3, 5), 0), (Q(1, 2), 1), (Q(1, 5), 1),
                         (Q(1, 6), 2), (Q(1, 10), 3), (Q(1, 1000), 250)]:
            self.assertEqual(len(visible(p)), count)

    def test_cubic_boundary(self):
        pair = [-Q(1, 25), Q(1)]
        self.assertEqual(jet(pair, Q(1, 6)), (0, Q(4, 625)))
        self.assertEqual(jet(pair, Q(1, 6) + Q(1, 10000)), (0,))

    def test_new_distinction_at_each_odd_order(self):
        c = [Q(1)]
        for k in range(1, 16, 2):
            edge = Q(1, 2*k)
            self.assertFalse(any(jet(c, edge + Q(1, 10000))))
            self.assertNotEqual(jet(c, edge)[-1], 0)
            c = cancel(c, k)
