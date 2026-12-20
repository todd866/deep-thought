"""Compare the formula with direct intersection of allowed drift intervals."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from unittest import TestCase


def count(y, d):
    return 1+sum(2**sum(v-u < 2*d for v in y[i+1:]) for i, u in enumerate(y))


def feasible(y, d, s, bits):
    # True permits equality. False needs strict negativity even for jitter -d.
    least = max([-s]+[-v-d for v, b in zip(y, bits) if b])
    return least <= s and all(least < d-v for v, b in zip(y, bits) if not b)


class PhaseSpacingTest(TestCase):
    def test_all_ties_and_boundaries(self):
        d, s = F(1, 20), F(2, 5)
        for n in range(6):
            for y in combinations_with_replacement([i*d for i in range(-2, 3)], n):
                actual = sum(feasible(y, d, s, b) for b in product((0, 1), repeat=n))
                self.assertEqual(count(y, d), actual)

    def test_hundred(self):
        d = F(1, 1000)
        for group, patterns, bits in ((1, 101, 7), (10, 10231, 14), (100, 2**100, 100)):
            y = [2*d*(i//group) for i in range(100)]
            self.assertEqual(count(y, d), patterns)
            self.assertEqual((patterns-1).bit_length(), bits)
