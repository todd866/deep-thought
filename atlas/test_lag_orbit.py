"""Rational checks using sampled threshold curves and exact trapezoids."""
from fractions import Fraction as F
from itertools import product, combinations
from unittest import TestCase


def area(xs):
    levels = sorted({F(0), *map(abs,xs)})
    values = [sum(max(abs(x)-t,0) for x in xs) for t in levels]
    return sum(((b-a)*(y+z)/2 for a,b,y,z in
                zip(levels,levels[1:],values,values[1:])), F(0))


def recover(z,c,s):
    a,b,d = [area([i*x+j*y for x,y in z]) for i,j in [(c,-s),(1,0),(c,s)]]
    return 2*b,(a+d-2*c*c*b)/(s*s),(d-a)/(2*c*s)


class TestOrbit(TestCase):
    def test_moments(self):
        for seq in product((-1,0,1),repeat=6):
            z = list(zip(seq[::2],seq[1::2]))
            q,v,h = recover(z,F(3,5),F(4,5))
            self.assertEqual(q,sum(x*x for x,y in z))
            self.assertEqual(v,sum(y*y for x,y in z))
            self.assertEqual(h,sum(x*y for x,y in z))
            self.assertEqual(q*v-h*h,sum((x*b-y*a)**2
                             for (x,y),(a,b) in combinations(z,2)))

    def test_alias(self):
        line,circle = [(1,1),(1,1)],[(1,1),(1,-1)]
        for c,s in ((1,0),(0,1),(-1,0),(0,-1)):
            self.assertEqual([abs(c*x+s*y) for x,y in line],
                             [abs(c*x+s*y) for x,y in circle])
        self.assertNotEqual(recover(line,F(3,5),F(4,5)),
                            recover(circle,F(3,5),F(4,5)))
