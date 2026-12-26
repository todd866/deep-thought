from fractions import Fraction as F
from itertools import product
import unittest
from atlas.tower_tolerance import required
from atlas.tower_memory import states


class Tolerance(unittest.TestCase):
    def test_binary_events(self):
        # P has masses in quarters. Q is any binary product on the same grid.
        for p in product(range(5), repeat=4):
            if sum(p) != 4:
                continue
            x, y = sum(p[:2]), p[0]+p[2]
            independent = (x*y, x*(4-y), (4-x)*y, (4-x)*(4-y))
            for u, v in product(range(5), repeat=2):
                q = (u*v, u*(4-v), (4-u)*v, (4-u)*(4-v))
                common = [min(4*i, j) for i,j in zip(p,q)]
                for mask in product((0,1), repeat=4):
                    mass = sum(a*b for a,b in zip(common,mask))
                    pi = sum(a*b for a,b in zip(independent,mask))
                    self.assertLessEqual(mass**3, 16**2*pi)

    def test_sharp_diagonal(self):
        for r,t,m in product((1,3), (2,4), (10,100,1000)):
            p = [F(1,r*t*t)]*(r*t)+[F(t-1,t*m)]*m
            self.assertEqual(sum(p), 1)
            overlap = sum(p[:r*t])
            self.assertEqual(r*sum(a*a for a in p)-overlap**3, r*(1-overlap)**2/m)

    def test_bounds(self):
        for k in (4,8,10,12):
            self.assertEqual(required(k, 0), states(k))
            self.assertEqual(required(k, F(1,2)), (states(k)+7)//8)
        self.assertGreater(required(10,F(1,10)), 25000000000)
        with self.assertRaises(ValueError):
            required(10, 1)
