"""Check inclusion images independently from the product folding argument."""
from itertools import combinations_with_replacement, product
import unittest

if __package__:
    from .square_product import KINDS, vertices
    from .square_scale import inclusion, loop_bars, sphere_bars
else:
    from square_product import KINDS, vertices
    from square_scale import inclusion, loop_bars, sphere_bars


class ScaleTests(unittest.TestCase):
    def test_loops(self):
        for m in range(1,4):
            for kinds in combinations_with_replacement(KINDS,m):
                vs = vertices(kinds,((1,0),(0,1),(1,1))[:m])
                bars = loop_bars(kinds)
                old,short,long = (bars[1,2],bars[2,3],bars[2,4])
                self.assertEqual(inclusion(vs,1,1,2),(old,0,short+long))
                self.assertEqual(inclusion(vs,1,2,3),(short+long,long,long))
                self.assertEqual(inclusion(vs,1,3,4),(long,0,0))

    def test_new_holes(self):
        vs = vertices(("split",)*3,((0,0),)*3)
        self.assertEqual(inclusion(vs,3,2,3),(8,0,12))
        self.assertEqual(inclusion(vs,1,2,3),(41,5,5))
        self.assertEqual(sphere_bars(("split",)*3)[3,3,4],12)
        self.assertEqual(sphere_bars(("split",)*3)[3,4,6],1)

    def test_all_small_scale_changes(self):
        for kinds in combinations_with_replacement(KINDS,2):
            vs = vertices(kinds,((1,0),(0,1)))
            d = kinds.count("split")
            cube = set(product(range(2),repeat=d))
            for a,b in combinations_with_replacement(range(1,5),2):
                if a==b:
                    continue
                for dim in (1,2,3):
                    image = inclusion(vs,dim,a,b)[1]
                    small = inclusion(cube,dim,a//2,b//2)[1]
                    self.assertEqual(image,small)

    def test_weighted_axes(self):
        self.assertEqual(sphere_bars(("square","split"))[3,3,4],1)
        self.assertEqual(sphere_bars(("square",)*2)[3,2,3],4)
        self.assertEqual(sphere_bars(("path",)*3)[3,2,3],27)
