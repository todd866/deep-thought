"""Finite controls using rational turns, including delayed rejection."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_clock_orbit import turn, unit


def trace_error(q, s, t, depth):
    return abs(sum(2**-j*(unit(turn(s+t, j))-unit(q(j)+turn(t, j))).real
                   for j in range(depth)))


def targets(n):
    yield F(0)
    for k in range(n+12):
        yield F(4**k, 2)
        yield F(4**k)


class ClockBudgetTest(TestCase):
    def test_third_rejected_even_for_prefix_aligner(self):
        for n in (0, 3, 8, 12):
            depth = n+32
            tolerance = 2**(-n-11)
            tail = 4*2**-depth
            for s in (0, 4**n, -4**n, F(2*4**n, 3)):
                worst = max(trace_error(lambda j: F(1, 3), s, t, depth) for t in targets(n))
                self.assertGreater(worst-tail, tolerance)
                if s == F(2*4**n, 3):
                    self.assertLess(worst+tail, 4*2**-n)

    def test_hidden_prefix(self):
        k = 6
        shift = F(2*4**(k+13), 3)

        def q(j):
            return (F(1, 3)-turn(shift, j)) % 1

        for j in range(k+30):
            self.assertEqual(4*q(j+1) % 1, q(j))
            if j <= k+13:
                self.assertEqual(q(j), 0)
        self.assertEqual(q(k+14), F(1, 4))
        for n in range(k+1):
            worst = max(trace_error(q, 0, t, k+32) for t in targets(n))
            self.assertLess(worst+4*2**(-k-32), 2**(-n-11))
        # A later pass would require this chord to have length at most 1/4.
        self.assertGreater(abs(unit(q(k+14))-1), 0.25)
