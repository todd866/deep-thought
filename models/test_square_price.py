"""Compare analytic prices with independent face and measurement calculations."""
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt
from unittest import TestCase

from models.square_backward import corners
from models.square_price import apex_cost, choose, menu_squares


def triangle(a,b,c):
    """Minimum enclosing squared radius from the three squared sides."""
    a,b,c = sorted((a,b,c))
    if a+b <= c:
        return c/4
    return a*b*c/(4*a*b-(a+b-c)**2)


def best_face(lengths):
    return max(triangle(*(lengths[i,j] for i,j in combinations(face,2)))
               for face in combinations(range(4),3))


class PriceTest(TestCase):
    def test_faces(self):
        words = corners(1)
        for i in range(-50,101):
            r = F(i,100)
            lengths = {}
            for j,k in combinations(range(4),2):
                v = [a-b for a,b in zip(words[j],words[k])]
                lengths[j,k] = (1-r)*sum(a*a for a in v)+r*sum(v)**2
            a,b,c = menu_squares(r)
            self.assertEqual(a,max(lengths.values())/4)
            self.assertEqual(b,best_face(lengths))
            self.assertLessEqual(sqrt(c)-sqrt(b),sqrt(3)-sqrt(8/3)+1e-12)
        self.assertEqual(menu_squares(F(0)),(2,F(8,3),3))
        self.assertEqual([choose(0,p) for p in (0,.11,.25)], [4,3,2])

    def test_asymmetric_tetrahedra(self):
        # Three unit axes and a negative unit vector put zero in the hull.
        # Radius one follows from the boundary weights. Sum of squared
        # edge lengths divided by 16 is the centroid variance.
        for i,j in product(range(1,10),repeat=2):
            if i*i+j*j >= 100:
                continue
            den = 100+i*i+j*j
            unit = [F(20*i,den),F(20*j,den),F(200-den,den)]
            self.assertEqual(sum(a*a for a in unit),1)
            edges = {(a,b): 2+2*unit[a] if b==3 else F(2)
                     for a,b in combinations(range(4),2)}
            sigma = sqrt(sum(edges.values())/16)
            self.assertLess(1-sqrt(best_face(edges)),sigma*(1-sqrt(8/9)))

    def test_apex_witness(self):
        for r,fee in product((-.5,-.2,0,.3,.9,1),(0,.1,.5,1,3,4,5)):
            net,q = apex_cost(r,fee)
            b,h = 8*(1-r)/3,sqrt(16*(1+2*r)/3)
            z = q*net/(1-q)
            self.assertAlmostEqual(net,sqrt(b+z*z))
            self.assertLessEqual(abs(h-z)-fee,net+1e-12)
            if q:
                self.assertAlmostEqual(h-z-fee,net)
            if not fee:
                self.assertAlmostEqual(net**2,menu_squares(r)[2])
