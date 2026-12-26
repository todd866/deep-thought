import unittest
from itertools import product
from fractions import Fraction as F
from math import prod, exp, sqrt, log
from atlas.parity_arrow import SIGNS, law
from atlas.arrow_rate import aligned_overlap, displaced_overlap, rates


class ArrowRate(unittest.TestCase):
    def test_raw_pairs(self):
        for m,b in [(2,4),(3,3)]:
            for offset in range(m):
                n = m*b+offset
                r = F(3,5)
                def weight(w,start,d):
                    return prod(1+r*SIGNS[(d*i)%6]*prod(w[start+i*m:start+(i+1)*m])
                                for i in range(b))
                got = sum(min(weight(w,0,1),weight(w,offset,-1))
                          for w in product((1,-1),repeat=n))/2**n
                d = sum(SIGNS[j]!=SIGNS[-j] for j in range(b))
                self.assertEqual(got, displaced_overlap(b,r) if offset else aligned_overlap(d,r))

    def test_sandwich(self):
        for p in (0,.001,.01,.1,.5):
            m = 5
            r = (1-2*F(str(p)))**m
            for b in (6,12,30):
                for overlap,rate in zip((aligned_overlap(b//3,r),displaced_overlap(b,r)),rates(m,p)):
                    affinity = exp(-rate*m*b)
                    self.assertLessEqual(float(overlap),affinity+1e-13)
                    self.assertGreaterEqual(float(overlap)+1e-13,affinity/(b+1))

    def test_mixture(self):
        for p in (F(0),F(1,5)):
            t = law(2,12,p)
            error = sum(min(v,t[w[::-1]]) for w,v in t.items())/2
            r = (1-2*p)**2
            self.assertGreaterEqual(error,max(aligned_overlap(2,r),displaced_overlap(6,r))/24)

    def test_switch(self):
        for m in (2,5,10):
            p = (1-(1-((sqrt(5)-1)/2)**6)**(1/(2*m)))/2
            self.assertAlmostEqual(*rates(m,p))
            self.assertGreater(*rates(m,p/2))
            self.assertLess(*rates(m,p*2))
            self.assertAlmostEqual(min(rates(m,0)),log(2)/m)
            self.assertEqual(rates(m,.5),(0,0))
