"""Exact recurrence checks without polynomial simplification."""
from fractions import Fraction as F
from unittest import TestCase


def magnitude(r, u, gain):
    x = 0
    for v in u:
        x = r*x+gain*v
    return abs(x)


class LagContrastTest(TestCase):
    def test_sweep(self):
        block = (1, 1, -1, -1, 0)
        alternating = (1, -1, 1, -1, 0)
        samples = [F(j, 300) for j in range(301)]
        for normalized, peak in [(False, F(2, 3)), (True, F(1, 2))]:
            gaps = {}
            for r in samples:
                gain = 1-r if normalized else 1
                high = magnitude(r, block, gain)
                low = magnitude(r, alternating, gain)
                gaps[r] = high-low
                self.assertEqual(high-low, 2*r*r*(1-r)*gain)
                self.assertEqual(high > low, 0 < r < 1)
                margin = (high-low)/2
                self.assertEqual(high-margin, low+margin)
            self.assertEqual([r for r in samples if gaps[r] == max(gaps.values())], [peak])
