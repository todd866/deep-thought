from fractions import Fraction as F
from itertools import product
from math import cos, sqrt
from unittest import TestCase

from models.square_azimuth import best, cycle_score, menu_counts, observed


class AzimuthTest(TestCase):
    def test_layouts(self):
        self.assertEqual(menu_counts(), {0:3946,4:144,6:6})

    def test_direct(self):
        for x,y,c in product((0,.21,.86,1.9), (0,-.1,1.4), (.3,1)):
            self.assertAlmostEqual(observed(x,y,c), c*cos(x-y))
        for c in (0,.7,.8,1):
            self.assertAlmostEqual(cycle_score(4,c),(7+sqrt(2)*c)/9)
            self.assertAlmostEqual(cycle_score(6,c),(12+3*sqrt(3)*c)/18)

    def test_transitions(self):
        for point,left,right in ((1/sqrt(2),0,4),(2/(3*sqrt(3)-2*sqrt(2)),4,6)):
            self.assertEqual(best(point-1e-7)[1],left)
            self.assertEqual(best(point+1e-7)[1],right)

    def test_run_bounds(self):
        for t,u in product((F(i,20) for i in range(21)),repeat=2):
            p,q = (1-t*t)/2,(1-u*u)/2
            # Two boundary edges and one intervening edge when signs conflict.
            self.assertLessEqual(max(p+q,abs(p-q)+2*p*q)+t*u,1)
            # One boundary edge and its adjacent edge with unrestricted signs.
            self.assertLessEqual(p+2*p*q+t*u,1)
            self.assertLessEqual(2*p*q+t*u,1)
