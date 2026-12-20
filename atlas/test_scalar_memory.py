"""Exact checks for scalar binary memory x -> (x + 2*bit) / 3."""
from fractions import Fraction
from itertools import product
import unittest

HALF = Fraction(1, 2)


def encode(word):
    x = Fraction(0)
    for bit in word:
        x = (x + 2 * bit) / 3
    return x


def decode(x, n):
    bits = []
    for _ in range(n):
        bit = int(x >= HALF)
        bits.append(bit)
        x = 3 * x - 2 * bit
    return tuple(reversed(bits)), x


class ScalarMemoryTest(unittest.TestCase):
    def test_exhaustive_words_and_gaps(self):
        for n in range(1, 11):
            states = {w: encode(w) for w in product((0, 1), repeat=n)}
            self.assertEqual(len(set(states.values())), 2**n)
            min_margin = min((2 * w[-1] - 1) * (x - HALF) for w, x in states.items())
            self.assertEqual(min_margin, Fraction(1, 6))
            for w, x in states.items():
                self.assertEqual(decode(x, n), (w, 0))
            xs = sorted(states.values())
            self.assertEqual(min(b - a for a, b in zip(xs, xs[1:])), Fraction(2, 3**n))

    def test_oldest_bit_midpoint_ambiguity(self):
        for n in range(1, 11):
            eps = Fraction(1, 3**n)
            for tail in product((0, 1), repeat=n - 1):
                x0, x1 = encode((0,) + tail), encode((1,) + tail)
                mid = (x0 + x1) / 2
                self.assertEqual((x0 + eps, x1 - eps), (mid, mid))
                self.assertEqual(decode(mid, n - 1), (tail, Fraction(1, 3)))

    def test_noisy_invariant_endpoints(self):
        low, high = Fraction(-1, 6), Fraction(7, 6)
        for b in (0, 1):
            left = (low + 2*b)/3 - Fraction(1, 9)
            right = (high + 2*b)/3 + Fraction(1, 9)
            self.assertEqual((left, right), (HALF, high) if b else (low, HALF))
