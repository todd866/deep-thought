"""Exact arithmetic for times expressed in units of π/L."""
from fractions import Fraction as F
from itertools import product
import unittest


def alias(times, cells=16):
    """Return a positive integer frequency multiplier and the colliding indices."""
    seen = {}
    for m in range(cells ** len(times) + 1):
        key = tuple(int(cells * ((m * t) % 1)) for t in times)
        if key in seen:
            return m - seen[key], m, seen[key]
        seen[key] = m
    raise AssertionError("pigeonhole bound failed")


class Bandwidth(unittest.TestCase):
    def test_irregular(self):
        grid = (F(0), F(1, 16), F(13, 29), F(271, 103), F(-5, 7))
        for k in range(4):
            for times in product(grid, repeat=k):
                a, m, n = alias(times)
                self.assertTrue(1 <= a == m - n <= 16**k)
                for t in times:
                    self.assertLess(min(a*t % 1, -a*t % 1), F(1, 16))

    def test_three_fixed(self):
        # The half-signal common observation works inside a sixth of a turn mod π.
        grid = (F(0), F(1, 6), F(1, 5), F(1, 20), F(1, 80), F(1, 320), F(137, 11))
        for times in product(grid, repeat=3):
            a, _, _ = alias(times, 6)
            self.assertTrue(1 <= a <= 216)
            for t in times:
                self.assertLess(min(a*t % 1, -a*t % 1), F(1, 6))

    def test_schedule(self):
        for j in range(101):
            t = F(1, 5 * 4**j)
            # Phase is increasing between these exact endpoints.
            self.assertEqual(4**j * t, F(1, 5))
            self.assertEqual(4**(j+1) * t, F(4, 5))

    def test_adversarial_schedule(self):
        for k in range(1, 4):
            times = [F(1, 5 * 4**j) for j in range(k)]
            a, _, _ = alias(times)
            self.assertGreater(a, 4**k)


if __name__ == "__main__":
    unittest.main()
