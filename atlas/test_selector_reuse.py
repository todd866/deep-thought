"""Compute exact decision alphabets from the actual dynamical models."""
from collections import Counter
from fractions import Fraction
from itertools import product
from unittest import TestCase
from atlas.test_selector_horizon import pair_member, distribution, noise


def pair(t):
    a,b = [noise(distribution(pair_member(t,1,longer), t+2), t+2)
           for longer in (False,True)]
    assert sum(a) == sum(b)
    return list(zip(a,b))


def rows(classes, contexts):
    return {tuple(a*x > b*y for x,y in contexts) for a,b in classes}


def accuracy(pairs,code):
    d = Counter()
    for (i,(a,b)),(j,(c,d2)) in product(enumerate(pairs), repeat=2):
        d[code(i),code(j)] += a*c-b*d2
    return Fraction(1,2)+Fraction(sum(map(abs,d.values())),4*sum(a for a,b in pairs)**2)


def profile(t):
    pairs = pair(t)
    classes = sorted(set(pairs))
    one = rows(classes,[(1,1)])
    two = rows(classes,classes)
    assert all(a*x != b*y for a,b in classes for x,y in classes)
    return len(one),len(two),len(classes)


class TestReuse(TestCase):
    def test_small(self):
        self.assertEqual(profile(1),(2,5,6))
        self.assertEqual(accuracy(pair(1),lambda i:i),Fraction(59,96))
        self.assertEqual(accuracy(pair(1),lambda i:i>>2==i%2),Fraction(43,72))
        self.assertEqual(pair(1),[(1,0),(1,2),(3,2),(3,4),(1,2),(5,4),(3,4),(7,6)])
        c = sorted(set(pair(1)))
        contexts = c
        for expected in (5,5,6):
            self.assertEqual(len(rows(c,contexts)),expected)
            contexts = [(a*x,b*y) for a,b in c for x,y in contexts]

    def test_large(self):
        self.assertEqual(profile(10),(2,51,71))
        c = sorted(set(pair(10)))
        ctx = [(a*x,b*y) for a,b in c for x,y in c]
        self.assertTrue(all(a*x != b*y for a,b in c for x,y in ctx))
        self.assertEqual(len(rows(c,c+ctx)),71)
