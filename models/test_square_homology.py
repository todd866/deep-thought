"""Verify cycles in the full complex, not just the chosen cubes."""
from itertools import combinations, product
import unittest

if __package__:
    from .square_homology import check_spheres
    from .square_product import vertices
    from .square_path import edges
else:
    from square_homology import check_spheres
    from square_product import vertices
    from square_path import edges


class SphereTests(unittest.TestCase):
    def test_three_blocks(self):
        for t,rank in (("split",8),("path",27)):
            vs = vertices((t,)*3,((0,0),)*3)
            choices = edges(vertices((t,),((0,0),)))
            cubes = [{sum(xs,()) for xs in product(*triple)}
                     for triple in product(choices,repeat=3)]
            self.assertEqual(check_spheres(vs,3,cubes),(rank,rank))

    def test_partial_lower_bound(self):
        vs = vertices(("square",)*2,((0,0),)*2)
        cubes = [{x for x in vs if all(x[i]==0 for i in range(4) if i not in axes)}
                 for axes in combinations(range(4),3)]
        self.assertEqual(check_spheres(vs,3,cubes),(9,4))
