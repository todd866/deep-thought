"""Compare forced histories to exact conditional losses."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_fibers import forced, replay, risks, seeds
else:
    from square_fibers import forced, replay, risks, seeds


class FiberTests(unittest.TestCase):
    def test_moving_risk(self):
        for n in range(1,6):
            law = risks(n)
            expected = {}
            pooled = Counter()
            for w in product((0,1),repeat=n-1):
                for key,_ in seeds(n):
                    x = forced(w,key)
                    self.assertNotIn((x,w),expected)
                    expected[x,w] = F(1,9)
                    for i in range(3):
                        words,_ = replay(x+(i,),key)
                        self.assertEqual({m[:-1] for m in words},{w})
                    pooled[x] += F(1,9*2**(n-1))
            self.assertEqual(dict(law),expected)
            self.assertEqual(sum(pooled.values())/3**(n-1),F(2,3)**n/6)
            self.assertEqual(max(pooled.values()),F(1,9)*F(3,4)**(max(0,n-2)//2))

    def test_posterior_gap(self):
        n = 4
        law = risks(n)
        for x in product(range(3),repeat=n-1):
            posterior = Counter()
            for key,_ in seeds(n):
                # Uniform prior and uniform message prefix cancel.
                words,_ = replay(x+(0,),key)
                for m,p in words.items():
                    posterior[m[:-1],key] += p
            for w in product((0,1),repeat=n-1):
                masses = [posterior[w,key] for key,_ in seeds(n)]
                self.assertEqual(sum(masses),1)
                if law[x,w]:
                    self.assertEqual(max(masses),1)
                else:
                    self.assertLessEqual(max(masses),F(1,2))

    def test_same_input_different_risk(self):
        law = risks(4)
        self.assertEqual(law[(0,0,0),(0,0,0)],0)
        self.assertEqual(law[(0,0,0),(0,1,0)],F(1,9))
