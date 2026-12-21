"""Independent finite checks for the reversible clock bounds."""
import unittest
from itertools import permutations


def feasible(size, horizon, error):
    # Bit j means age depth+j. Relabel each layer so short moves are identity.
    schedules = {(1,) + (0,) * (size - 1)}
    for depth in range(1, horizon + 1):
        mask = (1 << (horizon - depth + 1)) - 1
        following = set()
        for short in schedules:
            for long in set(permutations(short)):
                cells = tuple(sorted((a | (b << 1)) & mask for a, b in zip(short, long)))
                if all(x.bit_length() - (x & -x).bit_length() <= 2 * error for x in cells):
                    following.add(cells)
        schedules = following
    return bool(schedules)


class SelectorLimit(unittest.TestCase):
    def check_clock(self, horizon, error):
        size = max(0, horizon // 2 - error) + 1
        reachable = {(0, 0)}
        peak = 0
        for age in range(1, horizon + 1):
            following = set()
            for t, c in reachable:
                for u in (t + 1, t + 2):
                    low = (u + 1) // 2
                    step = u // 2 > 2 * error and low == (t + 1) // 2
                    self.assertLess(c + step, size)
                    marker = (c + step) % size
                    self.assertLessEqual(abs(low + marker + error - age), error)
                    peak = max(peak, marker)
                    following.add((u, marker))
            reachable = following
        return peak

    def test_long(self):
        self.assertEqual(self.check_clock(200, 5), 95)

    def test_edges(self):
        for horizon in range(16):
            for error in range(9):
                self.check_clock(horizon, error)

    def test_threshold(self):
        self.assertFalse(feasible(4, 10, 1))
        self.assertTrue(feasible(3, 8, 1))
