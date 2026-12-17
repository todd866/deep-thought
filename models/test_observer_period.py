from fractions import Fraction as F
import unittest

from models.observer_period import minimum, origin, period
from models.observer_rank import rank_cap


class Period(unittest.TestCase):
    def test_capacity(self):
        for n in range(3,401):
            v,h,s = period(n)
            if not h:
                continue
            cap = v+2*h
            self.assertEqual(rank_cap(n,cap),cap)
            self.assertEqual(rank_cap(n,cap+1),cap)
            offset = origin(n)
            self.assertLessEqual(offset.denominator,9*h*n)
            self.assertNotEqual((2*n*offset)%1,0)
            for j in (v,v+h-1):
                turn = (s*2**(j+h)-2**j)*offset
                self.assertIn(turn%1,(F(1,3),F(2,3)))
                self.assertEqual(((2**(j+6*h)-2**j)*offset)%1,0)
                self.assertEqual((2**(j+6*h)-2**j)%n,0)

    def test_minimum(self):
        self.assertEqual([minimum(m) for m in (5,6,12,16,32,64,128)], [7,11,19,19,37,67,131])
        for m in range(5,201):
            n = minimum(m)
            self.assertGreaterEqual(n,m+1)
            self.assertLess(2*n,9*(m+1))
            self.assertEqual(rank_cap(n,m+1),m+1)
            for k in range(m,n):
                self.assertLess(rank_cap(k,m+1),m+1)
                v,h,_ = period(k)
                if v+2*h == m:
                    self.assertGreaterEqual(h,3)
