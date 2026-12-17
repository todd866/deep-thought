from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import sqrt
from unittest import TestCase

from models.square_backward import optimum, six_upper, targets, variance
from models.square_azimuth import best


class BackwardTest(TestCase):
    def test_three_corner_balls(self):
        vectors = ((1,0,0),(0,F(3,5),F(4,5)),(F(12,13),0,F(5,13)))
        for parity in (-1,1):
            points = targets(vectors,parity)
            for j, missing in enumerate(points):
                for k, point in enumerate(points):
                    if j!=k:
                        self.assertEqual(sum((a+b)**2 for a,b in zip(missing,point)),4)

    def test_variance(self):
        vs = ((1,0),(0,1),(F(-3,5),F(4,5)),(-1,0),(0,-1))
        for triple in combinations_with_replacement(vs,3):
            for p in ((F(1,4),)*4,(F(1,2),F(1,3),F(1,6),0),(0,0,F(1,2),F(1,2))):
                self.assertLessEqual(variance(targets(triple,1),p),4)
        self.assertEqual(variance(targets(((1,0),)*3,1),(F(1,2),0,0,F(1,2))),4)

    def test_six(self):
        menu = [None,(0,0),(1,0),(0,1),(-.6,.8),(.2,.4),(-1,0)]
        for c in (0,.3,.7,12*sqrt(3)/23,1):
            bound = 18*optimum(c)[0]-12
            for triple in product(menu,repeat=3):
                self.assertLessEqual(six_upper(triple,c),bound+1e-12)
            exact = six_upper(((1,0),(.5,sqrt(3)/2),(-.5,sqrt(3)/2)),c)
            self.assertAlmostEqual(exact,3*sqrt(3)*c)

    def test_switch(self):
        crossing = 12*sqrt(3)/23
        self.assertAlmostEqual(optimum(crossing)[0],best(crossing)[0])
        for k in range(1,101):
            c = k/100
            score,n = optimum(c)
            self.assertEqual(n,4 if c < crossing else 6)
            self.assertEqual(score > best(c)[0]+1e-12,c < crossing)
