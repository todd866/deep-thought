"""Numerical controls for conditional and pooled record distributions."""
from itertools import product, permutations
from math import log
from unittest import TestCase


def kl(p,q):
    return sum(x*log(x/y) for x,y in zip(p,q) if x)


class Balance(TestCase):
    def test_arbitrary_priors(self):
        for p,w in product(((1,0,0),(.5,.3,.2)),((1,0),(.1,.9),(.5,.5))):
            for a,b in product(permutations(p),repeat=2):
                q = [1/3]*3
                m = [w[0]*x+w[1]*y for x,y in zip(a,b)]
                info = sum(v*kl(r,m) for v,r in zip(w,(a,b)) if v)
                self.assertAlmostEqual(kl(p,q),kl(m,q)+info)

    def test_indistinguishable_marginals(self):
        for h in range(2,20):
            for s in (0,1/h,.9,1):
                p = [s]+[(1-s)/(h-1)]*(h-1)
                rows = [p[i:]+p[:i] for i in range(h)]
                m = [sum(col)/h for col in zip(*rows)]
                for x in m:
                    self.assertAlmostEqual(x,1/h)
                self.assertAlmostEqual(sum(kl(r,m) for r in rows)/h,kl(p,[1/h]*h))

    def test_uninformative_control(self):
        p = [1.,0.]
        self.assertEqual(kl(p,p),0)
        self.assertAlmostEqual(kl(p,[.5,.5]),log(2))
