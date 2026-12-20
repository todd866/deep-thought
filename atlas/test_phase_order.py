"""Enumerate every noiseless two-query decision tree on the same three sensors."""
from fractions import Fraction as F
from itertools import product, combinations
from unittest import TestCase


def channels(a, b, c):
    return F(3*a+b-a*c+b*c, 4), F(b-c, 2), F(b+c, 2)


ROWS = [channels(*w) for w in product((-1, 1), repeat=3)]


class PhaseOrderTest(TestCase):
    def test_all_trees(self):
        winners = []
        for first in range(3):
            for branches in product(range(3), repeat=3):
                outputs = {(r[first], r[branches[int(r[first])+1]]) for r in ROWS}
                if len(outputs) == 8:
                    winners.append((first, branches))
        self.assertEqual(winners, [(0, (1, 1, 2)), (0, (1, 2, 2))])

    def test_sign_switch(self):
        def collision(error):
            for u, v in combinations(ROWS, 2):
                lo = max(u[0], v[0])-error
                hi = min(u[0], v[0])+error
                if lo > hi:
                    continue
                if lo < 0 and abs(u[1]-v[1]) <= 2*error:
                    return True
                if hi >= 0 and abs(u[2]-v[2]) <= 2*error:
                    return True
            return False
        self.assertFalse(collision(F(1, 2)-F(1, 10**9)))
        self.assertTrue(collision(F(1, 2)))

    def test_hidden_switch_ambiguity(self):
        # At zero different unknown offsets can make the same record.
        low = channels(-1, 1, 1)
        high = channels(1, -1, 1)
        self.assertEqual((low[0], low[1]), (high[0], high[2]))
        self.assertEqual((low[0], low[1]), (0, 0))
