"""Occluded-cell swap and L1 trial threshold for two-round slip coupling."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil
from unittest import TestCase

from atlas.test_slip_order import CELLS, emit, g, weight

PROBE, EAST = (4, 2), (4, 3)

def swap(c):
    return EAST if c == PROBE else PROBE if c == EAST else c

def hide(c):
    return None if c in (PROBE, EAST) else c

def record(xs, n, retained):
    start = (1,) + (0,) * (n - 1)
    second = start if retained else (0,) * n
    return (xs[:n] + (hide(xs[n]),) + xs[n + 1:],
            tuple(emit(s, c) for s, c in zip(start, xs[:n])),
            tuple(emit(s, c) for s, c in zip(second, xs[n:])))


class SlipOccludedTest(TestCase):
    def test_swap_bijection_and_l1_factors(self):
        for c in CELLS:
            self.assertEqual((swap(swap(c)), hide(swap(c))), (c, hide(c)))
            self.assertEqual(emit(1, c), emit(0, swap(c)))
        for s in (0, 1):
            self.assertEqual(len({(hide(c), emit(s, c)) for c in CELLS}), 25)
        self.assertEqual(sum(g(*c) for c in CELLS), 0)
        self.assertEqual(sum(abs(g(*c)) for c in CELLS), 48)
        self.assertEqual(sum(abs(g(*c) - g(*swap(c))) for c in CELLS), 4)

    def test_direct_records_and_l1(self):
        for n in (1, 2):
            keep, clear = Counter(), Counter()
            total = l1 = 0
            for xs in product(CELLS, repeat=2 * n):
                ys = xs[:n] + (swap(xs[n]),) + xs[n + 1:]
                w, rk = weight(xs), record(xs, n, True)
                self.assertEqual(rk, record(ys, n, False))
                total += w
                l1 += abs(w - weight(ys))
                if n == 1:
                    keep[rk] += w
                    clear[record(xs, n, False)] += w
            self.assertEqual((total, 2304**n % 12, l1), (625**n * (16**n + 1), 0, 2304**n // 12))
            if n == 1:
                self.assertEqual(len(keep), 625)
                self.assertEqual(sum(abs(keep[k] - clear[k]) for k in keep | clear), l1)

    def test_threshold(self):
        for n, t in ((1, 56), (2, 227), (10, 28467970)):
            num, den = 12 * 625**n * (16**n + 1), 2304**n
            self.assertEqual((4 * 48**(2 * n - 1), ceil(Fraction(num, den))), (den // 12, t))
            self.assertTrue((t - 1) * den < num <= t * den)
