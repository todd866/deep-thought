"""Exact interval feasibility with an independently disturbed comparator."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

from atlas.test_phase_order import ROWS


def fails(r, s, threshold, labelled):
    for u, v in combinations(ROWS, 2):
        for j, k in product((1, 2), repeat=2):
            if labelled and j != k:
                continue
            if abs(u[j]-v[k]) > 2*r:
                continue
            lo, hi = max(u[0], v[0])-r, min(u[0], v[0])+r
            if 2 in (j, k):
                lo = max(lo, threshold-s)
            # Difference branch requires a strictly negative threshold offset.
            if lo <= hi and (1 not in (j, k) or lo < threshold+s):
                return True
    return False


class PhaseHiddenTest(TestCase):
    def test_budget_boundaries(self):
        for i, j in product(range(13), repeat=2):
            r, s = F(i, 12), F(j, 12)
            self.assertEqual(fails(r, s, F(1, 2), False), r+s >= F(1, 2))
            self.assertEqual(fails(r, s, F(0), True), r >= F(1, 2) or r+s >= 1)

    def test_same_reports_independent_branches(self):
        rows = [u for u in ROWS if u[0] == 0]
        for n in range(1, 7):
            labels = {tuple(u.index(0, 1) for u in bank)
                      for bank in product(rows, repeat=n)}
            self.assertEqual(len(labels), 2**n)
