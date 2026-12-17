from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from models.square_lag import certificate, classify


def rotate(point, rotation):
    x, y = point
    a, b = rotation
    return a*x-b*y, b*x+a*y


def law(point, gap, first, second, h):
    """Signs X and reversed Y, averaged over four random starts."""
    out = {}
    for s, t in product((-1, 1), repeat=2):
        mass = 0
        for start in ((1,0), (0,1), (-1,0), (0,-1)):
            p = rotate(point, start)
            q = rotate(p, gap)
            u = (h,1)[first]*(1+p[first])
            v = (h,1)[second]*(1+q[second])
            mass += F((5+s*u)*(5+t*v), 400)
        out[s,t] = mass
    return out


class LagTest(TestCase):
    def test_rotations(self):
        for h, (a,b), (x,y) in product(
                (-1,1), [(1,0), (0,1), (0,-1), (-1,0), (F(3,5),F(-4,5))],
                [(0,0), (1,0), (F(1,2),F(1,2)), (F(-4,5),F(3,5))]):
            r2 = x*x+y*y
            same, xy, yx = [law((x,y), (a,b), i,j,h)
                            for i,j in ((1,1),(0,1),(1,0))]
            for s,t in same:
                self.assertEqual(same[s,t], F((5+s)*(5+t),100)+F(s*t*r2*a,200))
            if a == 0:
                self.assertEqual(same, law((0,0), (a,b), 1,1,h))
            for w in (-1,1):
                prob = sum(xy[s,t] if s*t == w else yx[s,t] for s,t in xy)/2
                self.assertEqual(prob, F(1,2)+F(w*h*r2*b,100))

    def test_thresholds(self):
        self.assertEqual([classify(400,k) for k in range(200,205)], [0,1,1,2,2])
        for k in range(401):
            self.assertEqual(classify(400,k), classify(400,400-k))

    def test_all_radii(self):
        self.assertEqual([v*10000//1 for v in certificate()], [7529,7549,8782])
