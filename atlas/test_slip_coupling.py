"""Coupled uniform-marginal two-step weights for Selector.lean."""
from collections import Counter
from itertools import product
from unittest import TestCase

ROW, COL = (0, 1, 1, 2, 3, 3, 4, 4), (4, 1, 3, 0, 2, 4, 1, 2)
BASE = ((0, 6, 6, 7, 0), (0, 1, 1, 2, 0), (3, 1, 1, 2, 2), (3, 3, 4, 4, 5), (5, 6, 4, 7, 5))
PROBE, WEST, EAST = (4, 2), (0, 2), (4, 3)
CELLS = tuple(product(range(5), repeat=2))
SWAPS = ({}, {PROBE: EAST, EAST: PROBE}, {PROBE: WEST, WEST: EAST, EAST: PROBE})
COUNTS = tuple(Counter(BASE[x][y] for x, y in CELLS)[t] for t in range(8))


def emit(s, cell):
    x, y = SWAPS[s].get(cell, cell)
    return BASE[x][y]


def weight(a, b):
    return 1 + (24 if a == PROBE and b == PROBE else 1 if a != PROBE and b != PROBE else 0)


def second_hist(w, s, y, u):
    hist = [0] * 8
    for a in CELLS:
        if emit(s, a) == y:
            for b in CELLS:
                hist[emit(u, b)] += w(a, b)
    return tuple(hist)


class SlipCouplingTest(TestCase):
    def test_selector_and_weight_marginals(self):
        self.assertEqual(len(CELLS), 25)
        self.assertEqual([emit(s, PROBE) for s in range(3)], [4, 7, 6])
        for s, (x, y) in product(range(3), CELLS):
            t = emit(s, (x, y))
            self.assertLess((x - ROW[t]) % 5, 2)
            self.assertLess((y - COL[t]) % 5, 2)
        for a in CELLS:
            self.assertEqual(sum(weight(a, b) for b in CELLS), 49)
            self.assertEqual(sum(weight(b, a) for b in CELLS), 49)
            for b in CELLS:
                w = weight(a, b)
                self.assertTrue(type(w) is int and w > 0 and w == weight(b, a))

    def test_second_state_distinguished_under_coupling_only(self):
        row_s = {a: sum(weight(a, b) for b in CELLS) for a in CELLS}
        col_s = {b: sum(weight(a, b) for a in CELLS) for b in CELLS}
        inds = ((lambda _a, _b: 1, 1), (lambda a, b: row_s[a] * col_s[b], 49 * 49))
        for s in range(3):
            marg2 = [[0] * 8 for _ in range(3)]
            for y in range(8):
                k = COUNTS[y]
                coupled = [second_hist(weight, s, y, u) for u in range(3)]
                self.assertEqual(len(set(coupled)), 3, (s, y))
                for u, hist in enumerate(coupled):
                    self.assertEqual(sum(hist), 49 * k)
                    delta, mult = (25 - k, 2 * k - 1) if y == emit(s, PROBE) else (-k, 2 * k)
                    self.assertEqual(hist, tuple(mult * COUNTS[z] + (delta if z == emit(u, PROBE) else 0) for z in range(8)))
                    marg2[u] = [a + b for a, b in zip(marg2[u], hist)]
                for ind, scale in inds:
                    hists = [second_hist(ind, s, y, u) for u in range(3)]
                    self.assertEqual(len(set(hists)), 1, (s, y))
                    self.assertEqual(hists[0], tuple(scale * k * COUNTS[z] for z in range(8)))
            self.assertEqual(marg2, [[49 * c for c in COUNTS]] * 3)

    def test_all_initial_states_and_transition_rows(self):
        # The weights above equal Lean's weights for c=24 divided by 25.
        for c in (0, 24, 10**9):
            def w(a, b):
                return 25+c + (25*(a == PROBE)-1)*(25*(b == PROBE)-1)
            if c == 24:
                for a,b in product(CELLS, repeat=2):
                    self.assertEqual(w(a,b), 25*weight(a,b))
            self.assertEqual(sum(abs(w(a,b)-(25+c)) for a,b in product(CELLS, repeat=2)), 48**2)
            signatures = set()
            for s in range(3):
                rows = [[second_hist(w,s,y,u) for u in range(3)] for y in range(8)]
                signatures.update(product(*rows))
            self.assertEqual(len(signatures), 3*3**8)
