"""Exact finite projections and infinite constant completions, in turns."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_timing_code import path


def weight(k):
    return F(1, 32*4**k)


def sample(bits, t=F(1, 2)):
    angles = path(0, 0, bits, t)
    return sum((angles[j]-t/3)/2**j for j in range(1, len(angles), 2))


class TimingSumTest(TestCase):
    def test_worst_infinite_completions(self):
        for k in range(6):
            p = weight(k)
            radius = 2*p/3
            for bits in product((False, True), repeat=k):
                y = sample(bits)
                self.assertEqual(sample(bits+(True,))-p/3, y+radius)
                self.assertEqual(sample(bits+(False,))+p/3, y-radius)

    def test_finite_gaps_and_waveform(self):
        for n in range(1, 7):
            words = list(product((False, True), repeat=n))
            values = [sample(word) for word in words]
            for word, y in zip(words, values):
                for t in (F(0), F(1, 3), F(2, 3), F(1)):
                    self.assertEqual(sample(word, t), 2*min(t, 1-t)*y)
            for k in range(n):
                stride = 2**(n-1-k)
                gap = min(values[j]-values[j-1] for j in range(stride, len(words), stride))
                self.assertEqual(gap/2, (2*weight(k)+weight(n-1))/3)
