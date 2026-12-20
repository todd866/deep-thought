"""Exact rational cross-age checks for the phase memory."""
from fractions import Fraction
from itertools import combinations
import unittest

from atlas.test_unclocked_memory import EPS, SUFFIXES, interval, run


class AgeLabelsTest(unittest.TestCase):
    def check_pair(self, n, m):
        b = int(n != 11)
        u = (0,) * (n-3) + (1, b, 1)
        v = (b,) * (m-3) + (0, b, 1)
        self.assertNotEqual(u[-3:], v[-3:])
        mid = (run(u) + run(v)) / 2
        for w in (u, v):
            err = (mid - run(w)) / run((0,) * len(w), Fraction(1))
            self.assertLessEqual(abs(err), EPS)
            self.assertEqual(run(w, err), mid)

    def test_six_labels_necessary(self):
        for i, j in combinations((11, 12, 13, 14, 15, 18), 2):
            self.check_pair(i, j)

    def test_late_clashes(self):
        for m in range(23, 37):
            self.check_pair(15, m)

    def test_saturating_clock(self):
        groups = {}
        state = 0
        for age in range(37):
            label = max(0, state - 11)
            if age >= 11:
                self.assertEqual(label, min(age - 11, 5))
                groups.setdefault(label, []).append(age)
            state = min(state + 1, 16)
        self.assertEqual(len(groups), 6)
        for ages in groups.values():
            spans = sorted((min(interval(n, s)[0] for n in ages),
                            max(interval(n, s)[1] for n in ages)) for s in SUFFIXES)
            self.assertTrue(all(a[1] < b[0] for a, b in zip(spans, spans[1:])))
