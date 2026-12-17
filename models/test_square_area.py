from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from models.square_area import finite_area, flow, tube_power


class AreaTest(TestCase):
    def test_disjoint_ages(self):
        # All pairs of permutations on four atoms and all symmetric label counts.
        for labels in ((0,-1,1,1),(0,0,-1,1),(0,-1,-1,1)):
            for pos,neg in product(permutations(range(4)),repeat=2):
                occupied = {i for i,l in enumerate(labels) if l == 0}
                for sign,update in ((1,pos),(-1,neg)):
                    live = {i for i,l in enumerate(labels) if l == 0}
                    for _ in range(5):
                        live = {update[i] for i in live if labels[update[i]] == sign}
                        self.assertFalse(occupied & live)
                        occupied |= live

    def test_translations(self):
        for n in range(1,9):
            self.assertEqual(finite_area(n,F(1,100))*(2*n+1),F(2401,2500))
            for word in product((-1,0,1),repeat=n):
                x = expected = 0
                for sign in word:
                    if x*sign >= 0:
                        x += sign
                    expected = expected or sign
                    self.assertEqual((x>0)-(x<0), expected)
                    self.assertLessEqual(abs(x),n)

    def test_chart(self):
        for n,sign,u in product((1,3,10,100),(-1,1),range(-4,5)):
            x = F(u,16)
            y = 8*tube_power(n,1)
            v,w = flow(x,y,sign,n)
            self.assertTrue(1 < sign*v < 2)
            self.assertLessEqual(w,F(1,4))
            self.assertEqual(flow(v,w,sign,-n),(x,y))
            self.assertEqual(flow(*flow(x,y,sign,1),sign,n-1),(v,w))

    def test_all_powers(self):
        for n,p in product((1,5,32,256),range(1,12)):
            self.assertLess(tube_power(n,p),F(1,2*n+1)**p)
            self.assertEqual(tube_power(n,p)*(1+n*F(9,4)**p)**(p+1),F(1,32)**p)

    def test_flat_profile(self):
        from math import exp, log
        from models.square_area import flat_tube
        for n in (1,2,30,1000,10**8):
            for u in range(29,37):
                q = u/16
                e = exp(1/q)
                qt = 1/log(e+2*n)
                self.assertLess(qt,1)
                stretch = (e+2*n)/e*(q/qt)**2
                self.assertLessEqual(8*float(flat_tube(n))*stretch,0.25)
                self.assertAlmostEqual(stretch*(qt/q)**2*exp(1/q-1/qt),1)
