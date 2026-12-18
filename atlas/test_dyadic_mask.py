from itertools import combinations
from unittest import TestCase
from atlas.dyadic_mask import lower,mask,readings,witness
from atlas.test_dyadic_record import bit


class Mask(TestCase):
    def test_periods(self):
        for s in [3,12,57,505,10000,393216]:
            for H in {1,s,max(1,s//10),max(1,s//256)} | {x for x in (48,192,3072,49152) if x<=s}:
                h,a = mask(H)
                self.assertLessEqual(h,H)
                self.assertTrue(all(0<=x<h for x in a))
                for p in range(3,s+1,3):
                    x,y = witness(h,p)
                    self.assertTrue(x%h in a and y%h in a)
                    self.assertEqual(y-x,p)
                    self.assertLessEqual(3*y,5*s)
                    self.assertNotEqual(bit(x),bit(y))
                self.assertEqual(readings(s,H),sum(i%h in a for i in range(1,5*s//3+1)))
                self.assertGreaterEqual(readings(s,H),lower(s,H))

    def test_capacity(self):
        for h in range(1,9):
            for code in range(1<<h):
                a = {i for i in range(h) if code>>i&1}
                for t in (h,2*h+1,5*h-1):
                    xs = [i for i in range(1,t+1) if i%h in a]
                    ds = {j-i for i,j in combinations(xs,2)}
                    self.assertLessEqual(len(ds),len(a)**2*(t//h+1))
