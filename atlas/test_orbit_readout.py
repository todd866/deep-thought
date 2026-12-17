"""Enumerate phase cells exactly, in units of pi."""
from fractions import Fraction
from math import comb
import unittest


def cells(n):
    cuts = sorted({Fraction(0), Fraction(1)} | {
        Fraction(2*i+1, 2*j) for j in range(1, n+1) for i in range(j)})
    for lo, hi in zip(cuts, cuts[1:]):
        t = (lo + hi) / 2
        yield sum((int(j*t + Fraction(1, 2)) % 2) << (j-1)
                  for j in range(1, n+1))


class OrbitReadout(unittest.TestCase):
    def test_common_shift(self):
        n = 8
        masks = set(cells(n))
        self.assertLessEqual(len(masks), 1+n*(n+1)//2)
        self.assertIn(0x55, masks)
        excluded = {m ^ flip for m in masks for flip in [0]+[1 << j for j in range(n)]}
        code = []
        for w in range(1 << n):
            if all(w ^ v not in excluded for v in code):
                code.append(w)
        self.assertGreater(len(code), 1)
        self.assertEqual({w ^ d for w in code for d in excluded}, set(range(256)))
        for w in code:
            for v in code:
                if v != w:
                    self.assertGreater(min((w ^ m ^ v).bit_count() for m in masks), 1)

    def test_message_count(self):
        k = 1000
        n = 8*k
        count = 1+n*(n+1)//2
        self.assertLessEqual(count, 2**25)
        self.assertLessEqual(2**2975 * count * 2**(5*k), 2**n)
        for r in range(1, 20):
            self.assertLessEqual(sum(comb(8*r, i) for i in range(r+1)), 2**(5*r))
