"""Exact checks for sum-constrained equilibrium records and independent errors."""
from collections import Counter
from itertools import product
from fractions import Fraction as F
from unittest import TestCase


class CollectiveRecord(TestCase):
    def test_projections(self):
        for q,n in [(2,8),(3,5),(4,4),(5,3)]:
            words = list(product(range(q),repeat=n))
            ready = [x for x in words if sum(x)%q==0]
            pooled = []
            for h in range(q):
                row = [((x[0]+h)%q,)+x[1:] for x in ready]
                self.assertTrue(all(sum(x)%q==h for x in row))
                for i in range(n):
                    self.assertEqual(Counter(x[:i]+x[i+1:] for x in row),
                                     Counter(product(range(q),repeat=n-1)))
                pooled.extend(row)
            self.assertEqual(Counter(pooled),Counter(words))

    def test_independent_flips(self):
        for n in range(1,9):
            for p in (F(0),F(1,10),F(1,2),F(1)):
                success = sum(p**sum(x)*(1-p)**(n-sum(x))
                              for x in product((0,1),repeat=n) if sum(x)%2==0)
                self.assertEqual(success,(1+(1-2*p)**n)/2)

    def test_paired_errors(self):
        for n in range(2,8):
            for i,j in product(range(n),repeat=2):
                x = [0]*n
                x[i] ^= 1
                x[j] ^= 1
                self.assertEqual(sum(x)%2,0)
