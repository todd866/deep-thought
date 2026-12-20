from fractions import Fraction as Q
from math import isqrt, prod
from unittest import TestCase


def pulse(t):
    return int(t > 0 and isqrt(t)**2 == t)


def select(n, i, state):
    tag, amplitude = state
    return amplitude * prod(Q(tag-j, i-j) for j in range(n) if j != i)


class CommonCut(TestCase):
    def test_lag_versus_clock(self):
        for k in range(2, 9):
            n = 2*k - 1
            self.assertLess(n-1, k*k)
            for i in range(n):
                time = k*k + i
                self.assertEqual([pulse(time-j) for j in range(n)],
                                 [int(i == j) for j in range(n)])
                self.assertEqual([pulse(time) for _ in range(n)], [int(i == 0)]*n)

    def test_reset_tag_spoofs_derivatives(self):
        for n in range(2, 10):
            self.assertEqual(len({(j, 0) for j in range(n)}), n)
            for j in range(n):
                for i in range(n):
                    self.assertEqual(select(n, i, (j, 0)), 0)
                    h = Q(1, 17)
                    slope = (select(n, i, (j, h)) - select(n, i, (j, -h))) / (2*h)
                    self.assertEqual(slope, int(i == j))

    def test_packing_margin_at_quarter_error(self):
        for n in (2, 7, 37):
            # Adverse perturbation shrinks all contrasts simultaneously.
            columns = [[3 if i == j else 1 for i in range(n)] for j in range(n)]
            for j, x in enumerate(columns):
                self.assertLessEqual(max(map(abs, x)), 5)
                for y in columns[:j]:
                    self.assertEqual(max(abs(a-b) for a, b in zip(x, y)), 2)
