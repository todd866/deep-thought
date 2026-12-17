from cmath import exp
from math import sqrt
from random import Random
import unittest
import pair_reader as p


class PairReader(unittest.TestCase):
    def test_parameters(self):
        self.assertEqual(set(p.EXP), set(range(1, 1024)))
        self.assertEqual(len(set(p.BASES) | {2*j for j in p.BASES}), 2046)
        self.assertEqual(p.COST, 4015624955)
        self.assertEqual(16*p.COST // (7*24000**2), 15)
        self.assertEqual(len(p.BASIS), 873)

    def test_decoder(self):
        rng = Random(804)
        for d in range(16):
            msg = rng.getrandbits(873)
            mask = sum(1 << j for j in rng.sample(range(1023), d))
            self.assertEqual(p.decode(p.encode(msg) ^ mask), msg)

    def test_near_threshold(self):
        rng = Random(170)
        msg = rng.getrandbits(873)
        word = p.encode(msg)
        a, c, s = p.AMPLITUDE, sqrt(5/8), sqrt(3/8)
        samples, cost, flips = [], 0, 0
        for i in range(p.N):
            sign = 1-2*((word >> i) & 1)
            u = exp(1j*rng.uniform(-3, 3))
            z, w = a*(c+1j*s)*u, sign*a*(c+1j*s)**2*u*u
            x, y = (a*c*u, sign*a*(-0.001+2j*c*s)*u*u) if i < 15 else (z, w)
            cost += abs(z-x)**2 + abs(w-y)**2
            flips += sign*(x*x*y.conjugate()).real < 0
            samples.append((x, y))
        self.assertLess(cost, 1)
        self.assertEqual(flips, 15)
        self.assertEqual(p.read(samples), msg)
