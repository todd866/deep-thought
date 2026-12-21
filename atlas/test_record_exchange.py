"""Check local modular gates, joint law and all single-coordinate deletions."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import log
import unittest


def gates(q, r, xs):
    for x in xs[1:]:
        r = (r-x) % q
    y, r = (r,)+xs[1:], xs[0]
    for x in y[1:]:
        r = (r+x) % q
    return r, y


class Exchange(unittest.TestCase):
    def test_local_gates(self):
        for q, n in product(range(2,6), range(1,6)):
            for r, *x in product(range(q), repeat=n+1):
                b, y = gates(q,r,tuple(x))
                self.assertEqual((b,sum(y)%q),(sum(x)%q,r))
                self.assertEqual(gates(q,b,y),(r,tuple(x)))

    def test_noisy_transfer(self):
        for q,n in product((2,3,4), range(2,6)):
            p = [F(2*i,q*(q-1)) for i in range(q)]
            u = [F(2*(i+1),q*(q+1)) for i in range(q)]
            out = Counter()
            for r, *x in product(range(q), repeat=n+1):
                b,y = gates(q,r,tuple(x))
                weight = p[r]*u[sum(x)%q]/q**(n-1)
                self.assertEqual(weight,u[b]*p[sum(y)%q]/q**(n-1))
                out[y] += weight
            self.assertEqual(sum(out.values()),1)
            for i in range(n):
                marginal = Counter()
                for y,v in out.items():
                    marginal[y[:i]+y[i+1:]] += v
                self.assertEqual(set(marginal.values()),{F(1,q**(n-1))})
            self.assertAlmostEqual(sum(v*log(v*q**n) for v in out.values() if v),
                                   sum(v*log(v*q) for v in p if v))
