"""Exact independent propagation and uncomputation checks."""
import unittest
from fractions import Fraction as F
from itertools import pairwise
from atlas.test_slip_drive import vertices, THIRD


def tick(u):
    return [(x, u[(i+1)%len(u)][1], u[i-1][2], a+l+u[i-1][2])
            for i, (x, l, r, a) in enumerate(u)]


def undo(u):
    return [(x, u[i-1][1], u[(i+1)%len(u)][2], a-u[i-1][1]-r)
            for i, (x, l, r, a) in enumerate(u)]


def init(f):
    return [(x, x, x, F(0)) for x in f]


class RelayTime(unittest.TestCase):
    def test_switch(self):
        for n in (2, 3, 5, 11):
            d = 2*n-1
            for a, b in pairwise(vertices(n)):
                for t in (F(0), F(1, 3), F(1)):
                    z = [THIRD-x-t*(y-x) for x, y in zip(a, b)]
                    h = [abs(x-round(x)) for x in z]
                    f = [2*x-(sum(h)-x)/d for x in h]
                    u = init(f)
                    for _ in range(n):
                        u = tick(u)
                    self.assertEqual([(d*x+s)/(2*d+1) for x, _, _, s in u], h)
                    for _ in range(n):
                        u = undo(u)
                    self.assertEqual(u, init(f))

    def test_distant_input(self):
        for n in (1, 2, 4, 17, 50):
            d = 2*n-1
            u = init([F(1)]+[F(0)]*d)
            v = init([F(0)]*(2*n))
            for _ in range(n):
                self.assertEqual(u[n], v[n])
                u = tick(u)
            self.assertEqual(u[n][3], 1)
            guess = F(1, 2*(2*d+1))
            self.assertEqual(F(1, 2*d+1)-guess, guess)
