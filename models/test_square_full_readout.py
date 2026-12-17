from itertools import combinations
from math import fsum, pi
from random import Random
import unittest
from models.square_full_readout import candidates, threshold, witness
from models.square_readout import measure


class FullReadout(unittest.TestCase):
    def decoded(self,x,r):
        seen = set()
        def query(i,j):
            self.assertTrue(0<=i<j<len(x))
            self.assertNotIn((i,j),seen)
            seen.add((i,j))
            return measure(x,[(i,j)])[i,j]
        results = candidates(len(x),r,query)
        self.assertLessEqual(len(seen),2*len(x)-3)
        self.assertTrue(any(max(abs(a-b) for a,b in zip(y,x))<1e-8 for y in results))
        return results

    def test_unique(self):
        rng = Random(911)
        for n in (*range(3,110),1025):
            r = .99*threshold(n)
            values = [rng.uniform(-1,1) for _ in range(n)]
            center = fsum(values)/n
            scale = r/max(abs(a-center) for a in values)
            x = tuple(scale*(a-center) for a in values)
            self.assertEqual(len(self.decoded(x,r)),1)

    def test_reflection(self):
        for n in range(3,49):
            limit = threshold(n)
            for r in (limit,(limit+pi/4)/2):
                if n<=4 and r==limit:
                    with self.assertRaises(ValueError):
                        witness(n,r)
                    x = (r,0.,-r) if n==3 else (r,-r,r,-r)
                    self.assertEqual(len(self.decoded(x,r)),1)
                    continue
                x,y = witness(n,r)
                for z in (x,y):
                    self.assertLessEqual(max(map(abs,z)),r+1e-14)
                    self.assertAlmostEqual(fsum(z),0.,places=12)
                self.assertNotEqual(x,y)
                edges = list(combinations(range(n),2))
                a,b = measure(x,edges),measure(y,edges)
                self.assertLess(max(abs(a[e]-b[e]) for e in edges),1e-13)
                found = self.decoded(x,r)
                self.assertEqual(len(found),2)
                self.assertTrue(any(max(abs(u-v) for u,v in zip(y,z))<1e-8 for z in found))
