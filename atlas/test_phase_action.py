"""Exact finite controls in turns. Multiply costs by (2π)² for radians."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_phase_slips import errors


def turns(n, j):
    return F(4**max(0, n-j), 3)


def bill(points):
    return sum((y-x)**2/(v-u) for (u, x), (v, y) in zip(points, points[1:]))


class PhaseActionTest(TestCase):
    def test_optimal_grid_and_midpoint_slips(self):
        for n in (0, 2, 7):
            for t in (F(0), F(1, 9), F(1, 2), F(1)):
                angles = [turns(n, j)*t for j in range(18)]
                mismatches = errors(angles)
                self.assertTrue(all(j >= n for j in mismatches))
                if t == F(1, 2):
                    self.assertEqual(mismatches, {j: F(1, 2) for j in range(n, 17)})
            for j in range(18):
                a = turns(n, j)
                grid = [F(0), F(1, 21), F(2, 3), F(17, 19), F(1)]
                self.assertEqual(bill([(t, a*t) for t in grid]), a*a)

    def test_midpoint_penalty_and_duration(self):
        for duration in (1, 7, 17):
            for winding in range(-3, 4):
                a = F(1, 3)+winding
                for delta in (F(0), F(1, 31), F(-1, 5)):
                    cost = bill([(0, 0), (F(duration, 2), a/2+delta), (duration, a)])
                    self.assertEqual(cost*duration, a*a+4*delta**2)
                    self.assertEqual(cost == F(1, 9*duration), winding == delta == 0)

    def test_tail_weights(self):
        for n in (0, 3, 6):
            for count in (2, 10, 30):
                flat = sum(turns(n, j)**2 for j in range(n, n+count))
                geometric = sum(turns(n, j)**2*F(1, 2**j) for j in range(n, n+count))
                self.assertEqual(flat, F(count, 9))
                self.assertEqual(geometric, F(2, 9*2**n)*(1-F(1, 2**count)))
