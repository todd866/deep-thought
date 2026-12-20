"""Independent finite enumeration via coordinate spans in integer boxes."""
from itertools import combinations, product
from unittest import TestCase


def masks(points, radius):
    out = {()}
    for r in range(1, len(points)+1):
        for labels in combinations(range(len(points)), r):
            if all(max(axis)-min(axis) < 2*radius
                   for axis in zip(*(points[i] for i in labels))):
                out.add(labels)
    return out


class PhaseCubeTest(TestCase):
    def test_corners_and_repetitions(self):
        for q, m in ((0, 2), (1, 3), (2, 2), (3, 1)):
            corners = list(product((-1000, 1000), repeat=q))*m
            self.assertEqual(len(masks(corners, 1000)), 1+2**q*(2**m-1))
            moved = [tuple(999 if v > 0 else -999 for v in pt) for pt in corners]
            self.assertEqual(len(masks(moved, 1000)), 2**len(corners))

    def test_one_missing_corner(self):
        for k in range(5):
            pts = list(product((-2, 2), repeat=k))[:-1]
            new = [tuple(x//2 for x in row) for row in pts]
            self.assertEqual(len(masks(pts, 2)), 2**k)
            self.assertEqual(len(masks(new, 2)), 2**(2**k-1))

    def test_partition(self):
        # Check every axis independently for four labels, including ties.
        for old in product(range(-2, 3), repeat=4):
            for offsets in product((-1, 0, 1), repeat=4):
                new = [x+s for x, s in zip(old, offsets)]
                c = min(new)+1
                if max(new) >= c+1:
                    continue
                for side in (False, True):
                    block = [x for x in old if (x >= c) == side]
                    if block:
                        self.assertLess(max(block)-min(block), 2)
