"""Exact count distributions. Given count k, sample a uniform k-subset."""
from fractions import Fraction as F
import unittest


class ParityError(unittest.TestCase):
    def test_extremes(self):
        for weights, accuracy in [({0:4629,1:5000,2:42,4:329},5000),
                                  ({0:5616,1:2368,2:2016},7632)]:
            p = {k:F(v,10000) for k,v in weights.items()}
            self.assertEqual(sum(p.values()),1)
            self.assertTrue(all(0<=k<=64 and v>=0 for k,v in p.items()))
            self.assertEqual(sum(v*k/64 for k,v in p.items()),F(1,100))
            self.assertEqual(sum(v*k*(k-1)/(64*63) for k,v in p.items()),F(1,10000))
            q = sum(v for k,v in p.items() if k%2)
            self.assertEqual(max(q,1-q),F(accuracy,10000))

    def test_every_order(self):
        from math import comb
        from models.square_parity_order import certificate, accuracy
        last = (F(0),F(1))
        independent = (1+F(98,100)**64)/2
        for r in range(1,65):
            lo,hi = accuracy(r)
            self.assertTrue(last[0]<=lo<=independent<=hi<=last[1])
            for tail in (False,True):
                _,_,weights = certificate(r,tail)
                for j in range(r+1):
                    self.assertEqual(sum(v*comb(k,j) for k,v in weights.items()),
                                     F(comb(64,j),100**j))
            last = lo,hi
        self.assertEqual(last,(independent,independent))
        self.assertEqual(accuracy(3),(F(596544,10**6),F(759232,10**6)))
