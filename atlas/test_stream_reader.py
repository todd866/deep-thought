from cmath import exp
from itertools import product
from math import cos, fsum, log2, pi, sin
import unittest
from atlas.joint_reader import bins_contrast
from atlas.reset_ledger import joint
from atlas.stream_reader import bit_update, optimum, read, retention, states


class StreamReader(unittest.TestCase):
    def test_integrated_bins(self):
        for n in (2, 3, 4):
            for w in (2, 4, 6, 8):
                single, pair = [], []
                for digits in product(range(w), repeat=n):
                    u = -pi/2 + (sum(digits)+.5)*2*pi/w
                    g = read(digits, w)
                    a = g*cos(u)*retention(w)**n
                    b = g*cos(3*u)*(sin(3*pi/w)/(3*pi/w))**n
                    single.append(a)
                    pair.append(.9*(9*a-b)/8)
                self.assertAlmostEqual(fsum(single)/w**n, optimum(n,w))
                if w % 4 == 0:
                    self.assertAlmostEqual(fsum(pair)/w**n, bins_contrast(n,w))

    def test_exhaustive_two_state_transitions(self):
        # Two arbitrary four-cell maps followed by an optimal final sign.
        # Integrate the first two angles on each cell, then the last exactly.
        maps = list(product(range(2), repeat=4))
        z = [exp(1j*k*pi/2)*retention(4)/4 for k in range(4)]
        best = 0.
        for first, left, right in product(maps, repeat=3):
            v = [0j, 0j]
            for i,j in product(range(4), repeat=2):
                v[(left,right)[first[i]][j]] += z[i]*z[j]
            best = max(best, 2/pi*sum(map(abs,v)))
        self.assertAlmostEqual(best, optimum(3,2))

    def test_ledger(self):
        for w in (2, 4, 6, 8):
            words = {x: w**-3 for x in product(range(w), repeat=3)}
            loss, reset = joint(words, lambda i,s,x: (s+x)%w)
            self.assertAlmostEqual(loss, 0.)
            self.assertAlmostEqual(reset, log2(w))

    def test_bit_shifts(self):
        for j in range(6):
            for b in (0, 1):
                self.assertEqual(sorted(bit_update(s,b,j) for s in range(64)),
                                 list(range(64)))
        for old, digit in product(range(64), repeat=2):
            s = old
            for j in range(6):
                s = bit_update(s, (digit >> j) & 1, j)
            self.assertEqual(s, (old+digit)%64)
        words = {x: 2**-12 for x in product(range(2), repeat=12)}
        loss, reset = joint(words, lambda i,s,x: bit_update(s,x,i%6))
        self.assertAlmostEqual(loss, 0.)
        self.assertAlmostEqual(reset, 6.)

    def test_target(self):
        for n,w in ((64,44), (256,88), (1024,176)):
            self.assertEqual(states(n,.602879),w)
            self.assertLess(optimum(n,w-1), .602879)
            self.assertGreater(optimum(n,w), .602879)
        self.assertEqual(optimum(3,1),0.)
        with self.assertRaises(ValueError):
            read([0],3)
