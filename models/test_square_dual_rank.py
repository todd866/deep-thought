from fractions import Fraction
from math import comb
import unittest
from models.square_dual_rank import certificate


class DualRank(unittest.TestCase):
    def test_integer_witnesses(self):
        seen = set()
        for B in (4,16,100,1000):
            t = Fraction(1,10000*B*B)
            for exp in (4,8,16,32,64):
                n = B**exp+4*B+1
                bound,w = certificate(n,t)
                if w is None:
                    continue
                b,N,k,r = w
                self.assertEqual(b,B)
                self.assertEqual(N,B**exp)
                M = b**(2*k)
                self.assertLess((r-1)*(M+N-1),N*M)
                self.assertGreaterEqual(r*(M+N-1),N*M)
                self.assertLess(comb(bound-2+k,k),r)
                self.assertGreaterEqual(comb(bound-1+k,k),r)
                seen.add(k)
        self.assertGreaterEqual(len(seen),2)

    def test_fallback(self):
        self.assertEqual(certificate(64,Fraction(1,10**10)),(4,None))
        with self.assertRaises(ValueError):
            certificate(12,0)
