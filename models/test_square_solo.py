"""Separate private randomness, a shared fair bit and a shared Bell pair."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import cos, pi, sqrt
import unittest

if __package__:
    from .square_recover import cycle_replies
else:
    from square_recover import cycle_replies


def mask(i, j):
    return int(j in (i, (i+1) % 3))


def diagonal(i, shared, private, parity):
    bits = [0] * 3
    bits[i] = shared
    bits[(i+1) % 3] = private
    bits[(i+2) % 3] = shared ^ private ^ parity
    return tuple(bits)


def law(i, j, cycle):
    joint = Counter()
    for s, a, b in product(range(2), repeat=3):
        if cycle:
            row, col = cycle_replies(i, j, a, b)
            row = tuple(x ^ (s * mask(i, k)) for k, x in enumerate(row))
            col = tuple(x ^ (s * mask(k, j)) for k, x in enumerate(col))
            prob = (1 + (-1)**(a+b) * cos((2*i-2*j-1)*pi/6))/8
        else:
            row, col = diagonal(i, s, a, 0), diagonal(j, s, b, 1)
            prob = F(1, 8)
        joint[row, col] += prob
    return joint


class SoloTests(unittest.TestCase):
    def test_local_laws_and_scores(self):
        for cycle in (False, True):
            score = 0
            for i, j in product(range(3), repeat=2):
                dist = law(i, j, cycle)
                for side in range(2):
                    marginal = Counter()
                    for pair, p in dist.items():
                        self.assertGreaterEqual(p, 0)
                        self.assertEqual(sum(pair[side]) % 2, side)
                        marginal[pair[side]] += p
                    self.assertEqual(len(marginal), 4)
                    for p in marginal.values():
                        self.assertAlmostEqual(p, 0.25)
                score += sum(p for (a, b), p in dist.items() if a[j] == b[i])
            if cycle:
                self.assertAlmostEqual(score/9, 2/3 + sqrt(3)/6)
            else:
                self.assertEqual(score/9, F(2, 3))

    def test_each_fixed_mask_component_has_only_two_replies(self):
        for i, s in product(range(3), range(2)):
            for side in range(2):
                def reply(bit):
                    word = cycle_replies(i, i, bit, bit)[side]
                    return tuple(x ^ (s * (mask(k, i) if side else mask(i, k)))
                                 for k, x in enumerate(word))
                self.assertNotEqual(reply(0), reply(1))
