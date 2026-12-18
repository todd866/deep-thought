from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product
from math import dist, pi, sin
import unittest

from atlas.quarter_schedule import witnesses
from atlas.test_quarter_noise import wheel


def brute(gaps, d, scale):
    """Enumerate pairs of phase lifts on an integer grid, in pi/scale units."""
    period = 2*scale
    states = {(0, 0)}
    for g in gaps:
        states = {(x, y) for a, b in states
                  for x in range(a-g, a+g+1) for y in range(b-g, b+g+1)
                  if abs((x-y+scale) % period - scale) <= 2*d}
    return max((a-b)//period for a, b in states if a % period == b % period == 0)


class Schedule(unittest.TestCase):
    def test_grid(self):
        for gaps in product((0, 1, 2, 4, 5), repeat=3):
            for d in (0, 1):
                sizes = [F(g, 4) for g in gaps]
                lifts = witnesses(sizes, F(d, 4))
                self.assertEqual(len(lifts)-1, brute(gaps, d, 4))
                self.check_record(sizes, F(d, 4), lifts)

    def check_record(self, sizes, d, lifts):
        self.assertEqual(len({a[-1] for a in lifts}), len(lifts))
        for a in lifts:
            self.assertEqual(a[0], 0)
            self.assertEqual(a[-1] % 2, 0)
            for x, y, g in zip(a, a[1:], sizes):
                self.assertLessEqual(abs(y-x), g)
        for column in zip(*lifts, strict=True):
            pts = [wheel(.5, pi*t) for t in column]
            obs = [(x+y)/2 for x, y in zip(pts[0], pts[-1])]
            for p in pts:
                self.assertLessEqual(dist(p, obs), sin(pi*d)/2**.5+1e-12)

    def test_order_and_parity(self):
        d = F(1, 6)
        for n, order in enumerate(((4,1,1,2,4), (4,4,2,1,1), (1,4,2,4,1)), 1):
            sizes = [i*d for i in order]
            lifts = witnesses(sizes, d)
            self.assertEqual(len(lifts), n)
            self.assertEqual(brute(order, 1, 6), n-1)
            self.check_record(sizes, d, lifts)
        self.assertEqual(len(witnesses([1], 0)), 1)
        self.assertEqual(len(witnesses([1, 1], 0)), 3)
        for sizes in ([3, 4, 5], [1, 7], [10], []):
            self.check_record(sizes, d, witnesses(sizes, d))

    def test_all_gap_orders(self):
        counts = Counter()
        for order in set(permutations((1, 1, 2, 4, 4))):
            sizes = [F(i, 6) for i in order]
            lifts = witnesses(sizes, F(1, 6))
            self.assertEqual(len(lifts), brute(order, 1, 6)+1)
            self.check_record(sizes, F(1, 6), lifts)
            counts[len(lifts)] += 1
        self.assertEqual(counts, {1: 3, 2: 26, 3: 1})

    def test_bad_inputs(self):
        for gaps, d in (([-1], 0), ([1], -1), ([1], F(1, 2))):
            with self.assertRaises(ValueError):
                witnesses(gaps, d)
