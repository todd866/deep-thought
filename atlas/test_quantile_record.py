from fractions import Fraction as Q
from itertools import product
import unittest

from atlas.quantile_record import encode, decode
from atlas.harmonic_inverse import recover, angles
from atlas.test_harmonic_inverse import read, rms


def cost(a, b):
    def stream(law):
        total = sum(p for _, p in law)
        return iter((x, Q(p)/total) for x,p in sorted(law) if p)
    u, v = stream(a), stream(b)
    x, p = next(u)
    y, q = next(v)
    loss = Q(0)
    while True:
        h = min(p, q)
        loss += h*(x-y)**2
        p, q = p-h, q-h
        try:
            if not p:
                x, p = next(u)
            if not q:
                y, q = next(v)
        except StopIteration:
            return loss


class QuantileRecord(unittest.TestCase):
    def check(self, law, grid):
        bits = encode(law, 4, grid)
        self.assertLessEqual(len(bits), 10*grid)
        estimate = decode(bits, 4, grid)
        self.assertEqual(sum(p for _, p in estimate), 1)
        self.assertLessEqual(cost(law, estimate), Q(4, grid)**2)

    def test_exhaustive(self):
        for weights in product(range(3), repeat=5):
            if any(weights):
                for m in (1, 2, 4, 8):
                    self.check(list(enumerate(weights)), m)

    def test_tails(self):
        for m in (16, 64, 256):
            self.check([(0, m*m-1), (4, 1)], m)
            self.check([(0, 1), (4, m*m-2)], m)
            self.check([(Q(i, 128), i+1) for i in range(513)], m)

    def test_invalid(self):
        for bits in ("", "1", "0", "000", "011110", "0x", "111"):
            with self.assertRaises(ValueError):
                decode(bits, 4, 2)
        with self.assertRaises(ValueError):
            encode([(5, 1)], 4, 4)

    def test_pipeline(self):
        truth = [0, .5, .5, 1.6, 2, 2.8, 4]
        y = angles(truth, [1/7]*7, .25, 512)
        for k in (32, 64, 128, 256):
            data = [v+(-1)**i/k**2 for i,v in enumerate(read(y,k))]
            x,w = recover(data, .25, 4)
            bits = encode(zip(x,w), 4, k)
            a,b = zip(*decode(bits, 4, k))
            self.assertLessEqual(rms(a,b,truth), rms(x,w,truth)+4/k)
