"""Compare the anchor bound to direct subset counts on small grids."""
from itertools import combinations, product
from math import comb
from unittest import TestCase

from atlas.test_phase_cube import masks


def bound(n, q, width):
    return sum(comb(n, j) << (width-j) for j in range(min(n, q, width)+1))


class PhaseAnchorTest(TestCase):
    def test_small_grids(self):
        for pts in combinations(product(range(3), repeat=2), 5):
            family = masks(pts, 1)
            w = max(map(len, family))
            self.assertLessEqual(len(family), bound(5, 2, w))
            for t in family:
                if not t:
                    continue
                anchors = {min(t, key=lambda i: pts[i][j]) for j in range(2)}
                low = [min(pts[i][j] for i in anchors) for j in range(2)]
                box = {i for i, row in enumerate(pts)
                       if all(a <= x < a+2 for x, a in zip(row, low))}
                self.assertTrue(anchors <= set(t) <= box)
                self.assertLessEqual(len(box), w)

    def test_nine(self):
        self.assertEqual((bound(1023, 9, 512)-1).bit_length(), 575)
        self.assertEqual((2**512+2**511-2).bit_length(), 513)

    def test_twins(self):
        for q in (1, 2, 3):
            for a in (10, 9):
                cube = list(product((-a, a), repeat=q))
                pts = cube+[tuple(50+x for x in row) for row in cube[:-1]]
                n = len(cube)
                expected = 2*n if a == 10 else 2**n+2**(n-1)-1
                self.assertEqual(len(masks(pts, 10)), expected)
