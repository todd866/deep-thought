"""Evaluate calibrated eigenfrequencies without subtracting nearby large roots."""
from math import sqrt
import unittest


def modes(a,q):
    top = (a*a+1+sqrt((a*a-1)**2+4*a*a*q))/2
    return sqrt(a*a*(1-q)/top), sqrt(top)


def shifts(a,q,r):
    return tuple(v/u for u,v in zip(modes(a,q),modes(a,r)))


class ClockPairTests(unittest.TestCase):
    def test_reciprocal(self):
        for a in (.125,.25,.5,.75,1,1.5,2,4,8):
            for q,r in ((.04,.36),(.9,.2),(.1,.99)):
                low,high = shifts(a,q,r)
                self.assertAlmostEqual(low,shifts(1/a,q,r)[0])
                self.assertAlmostEqual(high,shifts(1/a,q,r)[1])
                self.assertLess((low-1)*(high-1),0)
                self.assertAlmostEqual((low*high)**2,(1-r)/(1-q))

    def test_third_design(self):
        values = [shifts(a,.04,.36)[0] for a in (.5,1,2)]
        self.assertAlmostEqual(values[0],values[2])
        self.assertGreater(abs(values[0]-values[1]),.05)
