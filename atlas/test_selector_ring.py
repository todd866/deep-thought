"""Enumerate every minimal shift-compatible permutation through four bits."""
import unittest
from itertools import product
from collections import Counter
from fractions import Fraction
from atlas.test_selector_history import invert, visible, words


def shift(x, mask):
    return x[1:] + (x[0] ^ ((mask >> int('0'+''.join(map(str,x[1:])), 2)) & 1),)


def mass(x, p):
    return p**sum(x)*(1-p)**(len(x)-sum(x))


class TestSelectorRing(unittest.TestCase):
    def test_exhaust(self):
        for t in range(1, 5):
            states = list(words(t))
            for mask in range(1 << (2**(t-1))):
                step = {x: shift(x, mask) for x in states}
                self.assertEqual(set(step.values()), set(states))
                for x in states:
                    z, out = x, []
                    for _ in range(t):
                        out.append(z[0])
                        z = step[z]
                    self.assertEqual(tuple(out), x)
                    if not mask:
                        self.assertEqual(z, x)
                for p in (Fraction(1, 2), Fraction(1, 3)):
                    stationary = all(mass(x,p) == mass(y,p) for x,y in step.items())
                    self.assertEqual(stationary, p == Fraction(1, 2) or not mask)

    def test_weighted_inversion(self):
        for t in range(1, 6):
            p = Fraction(1, 3)
            dist = Counter({x:mass(x,p) for x in words(t)})
            self.assertEqual(sum(dist.values()), 1)
            self.assertEqual(invert(visible(dist,t),t), dist)

    def test_fair_counterexample(self):
        x = (0, 0)
        path = []
        for _ in range(4):
            path.append(x)
            x = shift(x, 3)
        self.assertEqual(path, [(0,0),(0,1),(1,1),(1,0)])
        self.assertEqual(x, path[0])
