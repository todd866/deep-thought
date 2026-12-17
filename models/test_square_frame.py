from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from models.square_frame import OUTCOMES, components, inner, limits


def direct(o, h, u, v):
    x, y, a, b = o
    total = 0
    for _ in range(4):
        total += (5+h*x*(1+u)+y*(1+v))*(5+h*a*(1-v)+b*(1+u))
        u, v = -v, u
    return F(total, 1600)


class FrameTest(TestCase):
    def test_full_pair(self):
        for u,v in [(0,0), (1,0), (F(1,2),F(1,2)), (F(-3,5),F(4,5))]:
            for h in (-1,1):
                self.assertEqual(sum(direct(o,h,u,v) for o in OUTCOMES), 1)
                for o in OUTCOMES:
                    a,b = components(o,u*u+v*v)
                    self.assertEqual(direct(o,h,u,v), a+h*b)
                    self.assertLessEqual(abs(b/a), F(8,17))

    def test_triangle_and_open_paths(self):
        # Average over all vertex signs, keeping the edge order 01,12,20.
        gauges = [(s*t,t*w,w*s) for s,t,w in product((-1,1),repeat=3)]
        for n in (1,2,3):
            for outcomes in product(OUTCOMES,repeat=n):
                rows = [components(o,1) for o in outcomes]
                mass = sum(prod(a+h*b for (a,b),h in zip(rows,g))
                           for g in gauges)/8
                expected = prod(a for a,b in rows)
                if n == 3:
                    expected += prod(b for a,b in rows)
                self.assertEqual(mass, expected)

    def test_separation(self):
        self.assertEqual(inner(0,0), F(28942,361675))
        self.assertEqual(inner(0,1), inner(0,0))
        self.assertEqual(inner(1,1), F(30721841,379758750))
        self.assertEqual(limits(8), (6517893973,104789145583))
        for k in (1,2):
            means = [0,0]
            second = 0
            for seq in product(OUTCOMES,repeat=k):
                a = prod(components(o,0)[0] for o in seq)
                b = [prod(components(o,r)[1] for o in seq) for r in (0,1)]
                score = (b[1]-b[0])/a
                for r in (0,1):
                    means[r] += (a+b[r])*score
                second += a*score**2
            self.assertEqual(means, [0,inner(1,1)**k-inner(0,0)**k])
            self.assertEqual(second, means[1])
