from itertools import product
from math import comb,fsum
from unittest import TestCase
from atlas.reset_ledger import entropy,independent,joint
from atlas.merge_read import schedule


class ResetLedger(TestCase):
    def test_full_word_tables(self):
        for n in range(1,7):
            p = .3
            words = {w:p**sum(w)*(1-p)**(n-sum(w)) for w in product((0,1),repeat=n)}
            for e in range(n):
                optimum = None
                for width in range(1+min(e+1,n-e),n+2):
                    steps = list(schedule(n,e,width))
                    def update(i,s,b):
                        lo,hi,_ = steps[i]
                        return min(hi,max(lo,s+b))
                    a,b = joint(words,update)
                    lost,reset,seen = independent(n,e,width,p)
                    self.assertAlmostEqual(a,lost)
                    self.assertAlmostEqual(b,reset)
                    self.assertAlmostEqual(lost+reset,seen)
                    if optimum is None:
                        # Always clamp, even when more states would fit.
                        def clamp(i,s,b):
                            return min(e+1,max(e-(n-i-1),s+b))
                        optimum = sum(joint(words,clamp))
                    self.assertLessEqual(optimum,seen+1e-10)

    def test_closed_forms(self):
        for n in (4,12,64):
            for p in (.1,.5,.75):
                expected = p*fsum(entropy([q,1-q]) for q in
                                  ((1-p)**i for i in range(n)))
                lost,reset,seen = independent(n,0,2,p)
                self.assertAlmostEqual(lost,expected)
                self.assertAlmostEqual(reset+lost,seen)
                probs = [comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)]
                self.assertAlmostEqual(independent(n,0,n+1,p)[1],entropy(probs))

    def test_correlated_reversal(self):
        words = {(0,1,0):.5,(1,1,1):.5}
        def early(i,s,x):
            return int(s+x>0)
        def late(i,s,x):
            return s+x if i<2 else early(i,s,x)
        for w in product((0,1),repeat=3):
            for f in (early,late):
                state = 0
                for i,x in enumerate(w):
                    state = f(i,state,x)
                self.assertEqual(state,int(any(w)))
        self.assertEqual(joint(words,early),(1,0))
        self.assertEqual(joint(words,late),(0,0))
