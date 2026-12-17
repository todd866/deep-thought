from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from models.square_asymmetric import certificates, margins, patterns


class AsymmetricTest(TestCase):
    def test_breakpoints(self):
        for row in certificates():
            self.assertTrue(all(x >= 0 for x in row.values()), row)
        # A looser cutoff leaves the middle estimate unproved.
        self.assertLess(margins(F(845,1000)**2,F(845,1000),F(3,5),
                                F(2195,1000))['small endpoint'],0)

    def test_patterns(self):
        rows = patterns()
        self.assertEqual(sum(rows.values()),64)
        self.assertEqual({k:v for k,v in rows.items() if k[-1]==3},
                         {(1,2,3):18,(0,3,3):3})

    def test_leaf_replacement(self):
        for x,y,z in product((-1,1),repeat=3):
            # Match two fixed targets x,y and force third. Every alternative
            # legal row does at most as well for each possible remote reply.
            for a,b in product((-1,1),repeat=2):
                self.assertLessEqual(a*x+b*y+a*b*z,2+x*y*z)
            # Follow by fixing the leaf sign x, changing the other variable.
            self.assertGreaterEqual(1+x*z*y,x*y+z)

    def test_axis_bound(self):
        for i,j in product(range(21), repeat=2):
            t,u = F(i,20),F(j,20)
            total = t*t+u*u
            if total <= 1:
                slope = 1-total
                self.assertLessEqual((1+slope)**2+2*total,4)
                self.assertLessEqual((F(1,2)+slope)**2+total,F(9,4))
