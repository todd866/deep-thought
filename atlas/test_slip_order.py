"""All-order uniform-marginal two-round coupling for Selector.lean."""
from itertools import product
from math import prod
from unittest import TestCase

from atlas.test_slip_coupling import CELLS, COUNTS, emit

ROW_W, COL_W = (1, -2, -2, 1, 2), (0, -2, 1, 2, -1)

def g(i, j):
    return ROW_W[i] * COL_W[j]

def weight(cells):
    return 16 ** (len(cells) // 2) + 1 + prod(g(*c) for c in cells)

def pair_hist(s, y, u):
    hist = [0] * 8
    for a in CELLS:
        if emit(s, a) == y:
            for b in CELLS:
                hist[emit(u, b)] += weight((a, b))
    return tuple(hist)

CONTRAST1 = tuple(
    tuple(sum(g(*c) for c in CELLS if emit(s, c) == y) for y in range(8))
    for s in range(3)
)


class SlipOrderTest(TestCase):
    def test_kernel_and_n1_scalar_marginals(self):
        self.assertEqual((sum(ROW_W), sum(COL_W)), (0, 0))
        self.assertEqual(max(abs(g(*c)) for c in CELLS), 4)
        vals = [weight((a, b)) for a, b in product(CELLS, repeat=2)]
        self.assertTrue(all(type(w) is int and w > 0 for w in vals))
        self.assertEqual((min(vals), max(vals)), (1, 33))
        self.assertEqual((weight(((4, 3), (4, 3), (4, 3), (4, 1))), weight(((4, 3),) * 4)), (1, 513))
        for drop in range(4):
            for rest in product(range(5), repeat=3):
                s = sum(weight((t[:2], t[2:])) for v in range(5) for t in (rest[:drop] + (v,) + rest[drop:],))
                self.assertEqual(s, 5 * 17)

    def test_n1_distinguishes_all_19683_states_and_transition_rows(self):
        self.assertTrue(all(v != 0 for row in CONTRAST1 for v in row))
        self.assertEqual([CONTRAST1[s][0] for s in range(3)], [1, 1, 1])
        signatures = set()
        for s in range(3):
            rows = [[pair_hist(s, y, u) for u in range(3)] for y in range(8)]
            for y, u in product(range(8), range(3)):
                self.assertEqual(rows[y][u], tuple(17 * COUNTS[y] * COUNTS[z] + CONTRAST1[s][y] * CONTRAST1[u][z] for z in range(8)))
                self.assertEqual(sum(rows[y][u]), 17 * 25 * COUNTS[y])
            signatures.update(product(*rows))
        self.assertEqual(len(signatures), 3 * 3**8)

    def test_n2_product_contrasts_nonzero_and_unique(self):
        tables = set()
        for s0, s1 in product(range(3), repeat=2):
            table = tuple(CONTRAST1[s0][y0] * CONTRAST1[s1][y1] for y0, y1 in product(range(8), repeat=2))
            direct = [0] * 64
            for a0, a1 in product(CELLS, repeat=2):
                direct[emit(s0, a0) * 8 + emit(s1, a1)] += g(*a0) * g(*a1)
            self.assertEqual(table, tuple(direct))
            self.assertTrue(all(table))
            self.assertEqual(table[0], 1)
            tables.add(table)
        self.assertEqual(len(tables), 9)

    def test_four_tag_retention_and_reset(self):
        from collections import Counter
        from functools import lru_cache

        @lru_cache(None)
        def batch(s, x, y):
            return emit(s[0], x), emit(s[1], y)

        start = (1, 2)
        keep, clear = Counter(), Counter()
        for a, b, c, d in product(CELLS, repeat=4):
            w = weight((a, b, c, d))
            first = batch(start, a, b)
            keep[first + batch(start, c, d)] += w
            clear[first + batch((0, 0), c, d)] += w
        self.assertEqual(keep[0, 0, 7, 0] - clear[0, 0, 7, 0], -2)
        for drop in range(4):
            reduced = Counter()
            for key in keep.keys() | clear.keys():
                reduced[key[:drop] + key[drop+1:]] += keep[key] - clear[key]
            self.assertFalse(any(reduced.values()))
