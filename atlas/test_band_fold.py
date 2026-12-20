from fractions import Fraction as F
from itertools import product
from unittest import TestCase


def distance(a,b,c,d):
    return min(max(abs(a-s*c),abs(b-s*d)) for s in (-1,1))


def measured(k,a,b,c,d):
    return max(abs(abs(a)-abs(c)),abs(abs(b)-abs(d)),
               F(abs(abs(a+b)-abs(c+d)),k))


class TestBandFold(TestCase):
    def test_signs(self):
        for k in (2,4,8,16):
            for q in product(range(-3,4),repeat=4):
                self.assertLessEqual(distance(*q),(k+1)*measured(k,*q))

    def test_tight(self):
        for n in (1,2,4,8,16,32):
            k = 2**n
            a = F(k+1,2)
            q = (a,a,a+1,-a)
            self.assertEqual(distance(*q),k+1)
            self.assertEqual(measured(k,*q),1)
            gap = []
            for j in range(101):
                u,v = F(j,100)**n,F(100-j,100)**n
                gap.append(abs(abs(u+v)-abs(u-v)))
            self.assertEqual(max(gap),F(2,k))
