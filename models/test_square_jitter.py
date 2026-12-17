from fractions import Fraction
from itertools import product
from math import comb
from unittest import TestCase

from models.square_jitter import bounds, smoothing_cost


class JitterTest(TestCase):
    def test_certificate(self):
        self.assertEqual(smoothing_cost(Fraction(49, 50)), Fraction(33, 25000))
        self.assertTrue(all(v > Fraction(755, 1000) for v in bounds()))

    def test_peak(self):
        for k in range(512):
            self.assertLessEqual((k+1)*comb(k,k//2)**2, 4**k)

    def test_alias(self):
        # h^2 = 1/2. Represent a+b*h by (a,b), masses scaled by 100.
        def pair(x, y, u, v):
            a, b = 5+x, 5+y
            return a*b + x*y*u*v/2, a*y*v + b*x*u

        for x, y in product((-1, 1), repeat=2):
            left = pair(x, y, -1, 1)
            right = pair(x, y, 1, 1)
            self.assertEqual(tuple((a+b)/2 for a,b in zip(left,right)),
                             pair(x, y, 0, 1))

    def test_random_repeat(self):
        for a, b in ((0, 0), (1, 0), (3, 4), (-4, 3), (-5, 0), (1, -3)):
            x, y = Fraction(a, 5), Fraction(b, 5)
            mean = second = 0
            for z in (x, y):
                law = {4: (6+z)/10, -6: (4-z)/10}
                for u, v in product(law, repeat=2):
                    mass = law[u]*law[v]/2
                    mean += mass*u*v
                    second += mass*(u*v)**2
            self.assertEqual(mean, (x*x+y*y)/2)
            self.assertLessEqual(second, 676)
        self.assertEqual(Fraction(676*64, 173056), Fraction(1, 4))
