from fractions import Fraction as F
from math import comb, sqrt
from unittest import TestCase

from models.square_drift import (N,K,PLANAR_UPPER,IDEAL_LOWER,tail,p_upper,
                                 pair_score,det_floor)


class DriftTest(TestCase):
    def test_tail(self):
        for n in range(12):
            for k in range(n+2):
                for p in (F(0),F(1,3),F(7,8),F(1)):
                    direct = sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(k,n+1))
                    self.assertEqual(tail(n,k,p),direct)
        with self.assertRaises(ValueError):
            p_upper(N+1)

    def test_design(self):
        self.assertGreater((8*PLANAR_UPPER-5)**2,3)
        self.assertLess((4*IDEAL_LOWER-2)**2,2)
        self.assertLess(p_upper(K),F(1,20))
        self.assertGreater(tail(N,K,IDEAL_LOWER),F(9,10))

    def test_planes(self):
        from math import cos, pi
        for i in range(36):
            for j in range(36):
                total = sum(pair_score(cos(k*pi/36)) for k in (i,j,i-j))
                self.assertLessEqual(total,3*(1+sqrt(3))/2+1e-12)
        self.assertAlmostEqual(pair_score(-.5),(1+sqrt(3))/2)
        self.assertAlmostEqual(pair_score(0),sqrt(2))

    def test_volume(self):
        from itertools import combinations_with_replacement
        for a,b,c in combinations_with_replacement(range(-8,9),3):
            x,y,z = (F(i,8) for i in (a,b,c))
            det = 1+2*x*y*z-x*x-y*y-z*z
            if det < 0:
                continue
            p = .5+sum(map(pair_score,(x,y,z)))/12
            self.assertLessEqual(det_floor(F(int(p*10**6),10**6)),det)

    def test_one_percent_loss(self):
        low = F(850017,10**6)
        self.assertLess((4*low-2)**2,2*F(99,100)**2)
        self.assertLess(p_upper(13542,16000),F(1,20))
        self.assertGreater(tail(16000,13542,low),F(9,10))
