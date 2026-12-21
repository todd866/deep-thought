"""Exact boundary models and visible score checks."""
from collections import Counter
from fractions import Fraction
from math import prod
import unittest
from atlas.test_selector_history import words, visible, invert
from atlas.test_selector_ring import mass, shift


def boundary(t, p):
    q = 1-p
    common = 2*q*p**t
    scale = (1-(t+1)*common)/(1-p**t-t*q*p**(t-1))
    return Counter({x: common if sum(x) >= t-1 else scale*mass(x, p)
                    for x in words(t)})


def relative(dist, p):
    return max(abs(z/mass(x,p)-1) for x,z in dist.items())


class TestTolerance(unittest.TestCase):
    def test_boundary(self):
        for t in range(2, 10):
            mask = 1 << (2**(t-1)-1)
            for p in (Fraction(1, 3), Fraction(1, 100), Fraction(49, 100)):
                P = boundary(t,p)
                self.assertEqual(sum(P.values()), 1)
                self.assertGreater(min(P.values()), 0)
                self.assertEqual(relative(P,p), 1-2*p)
                self.assertEqual({shift(x,mask):z for x,z in P.items()}, dict(P))
                x = (1,)*t
                orbit = set()
                for _ in range(t+1):
                    orbit.add(x)
                    x = shift(x,mask)
                self.assertEqual(len(orbit), t+1)
                self.assertEqual(x, (1,)*t)

    def test_noise_certificate(self):
        t, p = 4, Fraction(1,3)
        target = Counter({x:mass(x,p) for x in words(t)})
        base = visible(target,t)
        for alpha in (Fraction(1,10000), Fraction(1)):
            dist = Counter({x:(1-alpha)*v+alpha/2**t for x,v in target.items()})
            out = visible(dist,t)
            self.assertEqual(invert(out,t), dist)
            def score(r,y):
                return prod(2*b-1 if a else 2*(1-b) for a,b in zip(r,y))
            cap = max(sum(abs((out[y]-base[y])*score(r,y)) for y in out)/
                      (2**t*target[r]) for r in target)
            self.assertLessEqual(relative(dist,p), cap)
            self.assertEqual(cap < 1-2*p, alpha < 1)

    def test_four_states(self):
        self.assertEqual(boundary(2,Fraction(1,3)),
                         {(0,0):Fraction(5,9), (0,1):Fraction(4,27),
                          (1,0):Fraction(4,27), (1,1):Fraction(4,27)})
