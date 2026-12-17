from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_affine import reduction


class AffineTest(TestCase):
    def test_reconstruct(self):
        grid = [(1,0),(0,1),(F(3,5),F(4,5)),(F(12,13),F(5,13))]
        for n in (3,4,5,6):
            full = (1 << n)-1
            for axes in ([v]*n for v in grid):
                self.check_axes(axes,full)
            self.check_axes([grid[2+(i%2)] for i in range(n)],full)

    def check_axes(self, axes, full):
        for a,b in product(range(full+1), repeat=2):
            masks = a,b,a^b
            pieces = list(reduction(axes,masks))
            self.assertEqual(sum(p for p,_,_ in pieces),1)
            for p, kind, cells in pieces:
                self.assertGreaterEqual(p,0)
                self.assertTrue(all(0 <= d <= 1 and 0 <= t <= 1 for d,t in cells))
                if kind == "tilt":
                    self.assertLessEqual(sum(d*d+t*t for d,t in cells),1)
                if kind == "word":
                    self.assertTrue(all(t == 0 for _,t in cells))
            for i,k in enumerate(masks):
                expected = prod(z for j,(z,_) in enumerate(axes) if k >> j & 1)
                self.assertEqual(sum(p*c[i][0] for p,_,c in pieces),expected)
                t = prod(u for z,u in axes) if k == full else 0
                self.assertEqual(sum(p*c[i][1] for p,_,c in pieces), t)

    def test_matched_rows(self):
        # Last coordinate is the independent sign. Match at the two weighted
        # rows forces odd word parity and a sign at the remaining row.
        for n in range(3,7):
            sign = 1 << n
            for j,d,e in product(range(n),range(sign),range(sign)):
                left = (d,d^e,e)
                for right in ((0,sign,sign),(sign,sign,0),(sign,0,sign),(0,0,0)):
                    if left[0]^right[0] == 1 << j and left[2]^right[2] == sign:
                        self.assertEqual((left[1],right[1]),(1 << j,sign))
