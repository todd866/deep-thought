"""Direct distance-matrix checks of the radius-two product formula."""
from itertools import combinations_with_replacement, product
import unittest

if __package__:
    from .square_count import betti, direct
    from .square_homology import check_spheres
    from .square_product import vertices, KINDS
else:
    from square_count import betti, direct
    from square_homology import check_spheres
    from square_product import vertices, KINDS


class CountTests(unittest.TestCase):
    def test_all_small_products(self):
        for size in range(4):
            for kinds in combinations_with_replacement(KINDS,size):
                with self.subTest(kinds=kinds):
                    vs = vertices(kinds,((0,0),(0,1),(1,1))[:size])
                    self.assertEqual(direct(vs),betti(kinds))

    def test_missing_cycle(self):
        vs = vertices(("square",)*2,((0,0),)*2)
        cubes = [{x for x in vs if x[i]==v} for i,v in product(range(4),range(2))]
        self.assertEqual(check_spheres(vs,3,cubes),(9,8))
        even = {x for x in vs if sum(x)%2==0}
        self.assertEqual(check_spheres(vs,3,cubes+[even]),(9,9))

    def test_large_closed_form(self):
        self.assertEqual(betti(("path",)*4),(1,0,0,513))
        kinds = ("split",)*4
        self.assertEqual(betti(kinds),(1,241,0,144))
        self.assertEqual(direct(vertices(kinds,((0,0),)*4)),betti(kinds))
