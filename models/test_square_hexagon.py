"""Outward rational comparisons and a census of orientation conflicts."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from unittest import TestCase


def lower(x):
    return F(isqrt(int(F(x)*10**24)),10**12)


def upper(x):
    return lower(x)+F(1,10**12)


def h(x,root=upper):
    return (1+root((1+F(x))/2))/2


class HexagonTest(TestCase):
    def test_margins(self):
        target = (2*h(F(1,2),lower)+2*h(lower(3)/2,lower)+1)/5
        self.assertGreater(target,F('0.96639'))
        self.assertLess(32*(15*h(upper(F(3,5)))-15*target),F('2.21'))
        self.assertLess((2*h(0)+13*h(3/lower(13)))/15,target)
        self.assertLess(32*(h(0)+14*h(3/lower(14))-15*target),F('0.057'))
        self.assertLess((h(0)+14*h(3*(2+upper(3))/14))/15,F('0.96626'))
        self.assertLess(h(F(21,200))-F(179,3200),h(0,lower))
        self.assertLess(h(upper(F(40,3))/5),target)

    def test_sign_census(self):
        triples = list(combinations(range(6),3))
        counts = Counter()
        for bits in product((-1,1),repeat=10):
            signs = {(0,i):1 for i in range(1,6)}
            signs.update(zip(combinations(range(1,6),2),bits))
            bad = [(i,j,k) for i,j,k in triples if signs[i,j]*signs[i,k]*signs[j,k]<0]
            counts[len(bad)] += 1
            if 0<len(bad)<6:
                self.assertEqual(len(bad),4)
                self.assertEqual(len(set.intersection(*map(set,bad))),2)
        self.assertEqual(counts[0],1)
        self.assertEqual(counts[4],15)
        self.assertEqual(sum(counts.values()),1024)
