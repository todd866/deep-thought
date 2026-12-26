from fractions import Fraction as F
from itertools import product
from collections import Counter
import unittest
from atlas.parity_source import machine, extend, dimensions


class ParitySource(unittest.TestCase):
    def test_stationarity(self):
        for m,p in product(range(2,8), [F(1,4), F(1,2), F(3,4)]):
            v,edges = machine(m,p)
            self.assertEqual(v,[a+b for a,b in zip(*(extend(v,e) for e in edges))])

    def test_words(self):
        for m in (2,3,4):
            v,edges = machine(m,F(3,4))
            def visit(w,n,sign):
                if n == 2*m:
                    self.assertEqual(sum(w),F(1,2**n)*(1+F(sign,2*m)))
                    return
                for z,e in enumerate(edges):
                    visit(extend(w,e),n+1,sign*(-1)**z)
            visit(v,0,1)

    def test_mask_bijection(self):
        for source in product(range(2), repeat=5):
            outputs = Counter(tuple(x^a^b for x,a,b in zip(source,u,u[1:]))
                              for u in product(range(2),repeat=6))
            self.assertEqual(len(outputs),32)
            self.assertEqual(set(outputs.values()),{2})

    def test_exact_word_spans(self):
        for m,p,rev in product(range(2,9), [F(1,4),F(3,4)], [True,False]):
            dims = dimensions(m,p,rev)
            self.assertEqual(len(dims)-1,3*m-2)
            self.assertEqual(dims[-1],4*m-2)
            self.assertLess(dims[-2],dims[-1])
