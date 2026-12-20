"""Exact checks on the odd cycles used by the broadcast converse."""
from fractions import Fraction as F
from unittest import TestCase


def floor_cost(n, q):
    k = 1
    for _ in range(n):
        k = 2 * k + k // q + 1
    return k


class RadiusConverse(TestCase):
    def test_odd_cycle(self):
        for q in range(1, 33):
            t = F(1, 2*q + 1)
            rows = []
            for j in range(q):
                rows.extend([2*j*t, 1+(2*j+1)*t])
            rows.append(2*q*t)
            self.assertEqual(len(set(rows)), 2*q + 1)
            for a, b in zip(rows, rows[1:] + rows[:1]):
                self.assertEqual(abs(abs(a-b)-1), t)
                # Opposite-bit observation intervals touch at radius t/2.
                u, v = sorted([a, b])
                midpoint = (u + 1 + v)/2
                self.assertEqual(abs(midpoint-(u+1)), t/2)
                self.assertEqual(abs(midpoint-v), t/2)

    def test_above_minimum_radius(self):
        for n in range(1, 31):
            q = 2**n - 1
            labels = 2*q + 1
            self.assertEqual(floor_cost(n-1, q), q)
            self.assertEqual(floor_cost(n, q), labels + 1)
            self.assertEqual(F(1, 4*q + 2), F(1, 2*labels))

    def test_ten_readers_fixed_tolerance(self):
        for delta, q, minimum in ((F(1, 12), 3, 7362), (F(1, 30), 8, 3010)):
            self.assertLess(F(1, 4*q + 2), delta)
            self.assertGreaterEqual(F(1, 4*(q-1) + 2), delta)
            self.assertEqual(floor_cost(10, q), minimum)
            self.assertGreater(minimum, 2047)
