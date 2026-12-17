from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import pi
from unittest import TestCase

from models.square_lift import SIGNS, direct, lifted, shared_weight


def frame(angle):
    # A three-outcome qubit measurement with unequal probabilities.
    return [(3/8,1,0)]+[(5/16,-3/5,s*4/5*exp(1j*angle)) for s in SIGNS]


class LiftTest(TestCase):
    def test_contraction(self):
        for angles,c in [((.27,-1.23,.48),.83),((pi/2,0,-pi/2),1),((0,0,0),0)]:
            total = 0
            for args in product(frame(.3),frame(-.7),frame(.4),
                                product(range(2),repeat=2),product(SIGNS,repeat=3)):
                p = lifted(*args,angles,c)
                self.assertGreaterEqual(p,-1e-14)
                self.assertAlmostEqual(p,direct(*args,angles,c),places=13)
                total += p
            self.assertAlmostEqual(total,1)

    def test_first_draw(self):
        for first,site in product(frame(.5),frame(.8)):
            mass = sum(lifted(first,site,h,(0,1),b,(.2,.3,.4),1)
                       for h,b in product(frame(.6),product(SIGNS,repeat=3)))
            self.assertAlmostEqual(4*mass,shared_weight(first,site))
        self.assertEqual(shared_weight((.5,1,0),(.5,-1,0)),0)

    def test_series(self):
        for z,w in product((F(-3,5),F(0),F(4,5)),repeat=2):
            for n in (1,2,7,20):
                self.assertEqual(sum((-z*w)**k for k in range(n))+
                                 (-z*w)**n/(1+z*w),1/(1+z*w))
                self.assertLessEqual((1-z*z)*sum(z**(2*k) for k in range(n)),1)

    def test_centered_four_answers(self):
        for parity in SIGNS:
            triples = [(a,b,parity*a*b) for a,b in product(SIGNS,repeat=2)]
            for i,j in product(range(4),repeat=2):
                self.assertEqual(sum(x!=y for x,y in zip(triples[i],triples[j])),
                                 2*int(i!=j))

    def test_reverse_direction(self):
        from math import sqrt
        from models.square_azimuth import best
        for k in range(1,101):
            c = k/100
            reverse = (7+sqrt(1+c*c))/9
            self.assertEqual(reverse > best(c)[0], c < 12*sqrt(3)/23)
        c = 12*sqrt(3)/23
        self.assertAlmostEqual((7+sqrt(1+c*c))/9,best(c)[0])
