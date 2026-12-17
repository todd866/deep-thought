from itertools import product
from math import sqrt
import unittest
from models.square_strain import graph,coordinates,changed,gaps,target


class Strain(unittest.TestCase):
    def test_binary_certificate_patterns(self):
        m = 1/32
        for data in product((-m,0.,m),repeat=6):
            z,a,b,c,d,e = data
            old,new = coordinates(z,a,b)
            for (x,y,r),t in ((old,z),(new,target(z))):
                self.assertAlmostEqual(x*x+y*y+r*r,1.)
                self.assertEqual(x,a)
                self.assertAlmostEqual(x*t+y*sqrt(1-t*t),b)
            self.assertLessEqual(abs(changed(*data)-e),11*m*m)
            for rho in (1/8,1e-10):
                signal,leak = gaps(*data,rho)
                self.assertGreaterEqual(signal,rho/288)
                self.assertLessEqual(leak,11*rho*m*m/16)

    def test_all_quadratic_differences(self):
        # A quadratic minus another quadratic has at most two roots.
        # Dividing through by the leading coefficient preserves its roots.
        q = 67
        for b,c in product(range(q),repeat=2):
            self.assertLessEqual(sum((x*x+b*x+c)%q==0 for x in range(q)),2)
        zero = graph(0,q,2)
        self.assertEqual(len(zero & graph(q*q+q,q,2)),2)
        self.assertEqual(len(zero & graph(q,q,2)),1)
        self.assertEqual(len(zero & graph(1,q,2)),0)
        with self.assertRaises(ValueError):
            graph(0,65,2)
