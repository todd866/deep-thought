from fractions import Fraction as Q
from itertools import product
from unittest import TestCase
from atlas.smooth_joint import encode, decode


def corner_law(d, depth):
    n = 2**depth
    for path in product(range(2**d), repeat=depth):
        cell = tuple(sum(((v>>i)&1)*2**(depth-j-1) for j,v in enumerate(path))
                     for i in range(d))
        sign = (-1)**sum(i >= n//2 for i in cell)
        offsets = [max(i-n//2,n//2-1-i) for i in cell]
        # Nearest-wall distance is determined by the tied closest bins.
        j = min(offsets)
        mean = (j+Q(1,1+offsets.count(j)))/n
        yield cell, 1-2*sign*mean


class CriticalJoint(TestCase):
    def test_corner(self):
        for d in (2,3,4):
            for depth in (1,2,3):
                law = dict(corner_law(d,depth))
                n = 2**depth
                for i in range(d):
                    totals = {}
                    for x,v in law.items():
                        key = x[:i]+x[i+1:]
                        totals[key] = totals.get(key,0)+v
                    self.assertEqual(set(totals.values()), {n})
                bits = encode(law.values(),d,depth,critical=True)
                approx = decode(bits,d,depth,critical=True)
                self.assertEqual(sum(approx),n**d)
                for (x,v),y in zip(law.items(),approx):
                    rho_max = max(min(j+1,n-j) for j in x)/Q(n)
                    self.assertGreaterEqual(y,rho_max/4)
                    self.assertLessEqual(abs(y-v),Q(1,8*n))

    def test_plateau(self):
        for L in (Q(2), Q(201,100), Q(3)):
            a = Q(1,2)-1/L
            self.assertEqual(a>0, L>2)
            self.assertEqual(min(1,L*(Q(1,2)-a)),1)

    def test_mode(self):
        with self.assertRaises(ValueError):
            encode([1],2,0,critical=True,lip=2)
