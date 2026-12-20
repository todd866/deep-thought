"""Compare the binary lower bound with finite reversible recorders."""
from itertools import permutations, product
from math import log
from unittest import TestCase


def kl(p, q):
    return sum(x*log(x/y) for x,y in zip(p,q) if x)


def lower(s,h):
    return kl([s,1-s],[1/h,1-1/h])


class Divergence(TestCase):
    def test_tight_binary_writer(self):
        for n in range(1,7):
            h = 2**(n+1)-1
            for s in (0,.1,1/h,.5,.9,1):
                p = [s]+[(1-s)/(h-1)]*(h-1)
                for w in range(h):
                    power = 1 << ((w+1).bit_length()-1)
                    self.assertEqual([i for i in range(h) if (i*power+w)%h == w],[0])
                self.assertAlmostEqual(kl(p,[1/h]*h),lower(s,h))

    def test_exhaustive_permutations(self):
        for a,b in product(permutations(range(3)),repeat=2):
            for decoder in product(range(2),repeat=3):
                for p in ((1,0,0),(.1,.6,.3),(.25,.25,.5)):
                    score = sum(p[i]*(int(decoder[a[i]]==0)+int(decoder[b[i]]==1))
                                for i in range(3))/2
                    self.assertLessEqual(lower(score,2),kl(p,[1/3]*3)+1e-12)

    def test_input_independence_matters(self):
        # The memory already contains a uniformly random target. Its marginal
        # divergence is zero, while copying nothing succeeds with certainty.
        self.assertEqual(kl([.5,.5],[.5,.5]),0)
        self.assertGreater(lower(1,2),0)
