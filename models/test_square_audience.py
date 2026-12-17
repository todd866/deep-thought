"""Exact parity code reductions and simplicial ranks over the two-element field."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest


def faces(mask):
    return [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]


def support(groups, b):
    return list(product(*([v for v in range(g+1) if v & g == v and
                           v.bit_count() % 2 == b] for g in groups)))


def reduced(words, s):
    # The common denominator is the number of words in this level.
    return Counter((tuple(v & s for v in x), tuple(v & s for v in y))
                   for x in words for y in words
                   if all((a ^ b) & ~s == 0 for a, b in zip(x, y, strict=True)))


def rank(columns):
    pivots = {}
    for col in columns:
        while col:
            i = col.bit_length()
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return len(pivots)


def betti(k):
    cells = [[s for s in k if s.bit_count() == size] for size in (1, 2, 3, 4)]
    ranks = [0] + [rank(sum(1 << (s ^ v) for v in faces(s)) for s in layer)
                   for layer in cells[1:]] + [0]
    return [len(layer)-ranks[i]-ranks[i+1] for i, layer in enumerate(cells)]


class Audience(unittest.TestCase):
    def check_profile(self, q):
        full = len(q)-1
        levels = sorted(set(q))
        recovered = [0]*len(q)
        for low, high in zip(levels, levels[1:]):
            groups = [s for s in range(1, full+1) if q[s] >= high and
                      all(q[s ^ v] < high for v in faces(s))]
            a, b = [support(groups, bit) for bit in (0, 1)]
            self.assertTrue(set(a).isdisjoint(b))
            self.assertEqual(len(a), len(b))
            for s in range(full+1):
                left, right = reduced(a, s), reduced(b, s)
                if left == right:
                    continue
                self.assertTrue({x for x, _ in left}.isdisjoint(x for x, _ in right))
                recovered[s] += high-low
        self.assertEqual(recovered, list(q))

    def test_three_recipients(self):
        count = 0
        for middle in product((0, F(1, 2), 1), repeat=6):
            q = (0, *middle, 1)
            if all(q[s] <= q[s | i] for s in range(8) for i in (1, 2, 4)):
                self.check_profile(q)
                count += 1
        self.assertEqual(count, 129)

    def test_fixed_echo(self):
        for fillings, expected in [((), [1, 3, 0, 0]), ((7,), [1, 2, 0, 0]),
                                   ((7, 11, 13, 14), [1, 0, 1, 0])]:
            k = {s for s in range(16) if s.bit_count() <= 2} | set(fillings)
            self.assertEqual(betti(k), expected)
            self.check_profile([int(s not in k) for s in range(16)])
            # Swapped amplitudes (2,1)/sqrt(5) and (1,2)/sqrt(5).
            groups = [s for s in range(16) if s not in k and
                      all(s ^ v in k for v in faces(s))]
            a, b = [set(support(groups, bit)) for bit in (0, 1)]
            basis = a | b
            u = [2*int(x in a) + int(x in b) for x in basis]
            v = [int(x in a) + 2*int(x in b) for x in basis]
            norm = sum(x*x for x in u)
            self.assertEqual(norm, sum(y*y for y in v))
            overlap = F(sum(x*y for x, y in zip(u, v)), norm)
            tv = F(sum(abs(x*x-y*y) for x, y in zip(u, v)), 2*norm)
            self.assertEqual(tv, F(3, 5))
            self.assertEqual(tv**2 + overlap**2, 1)
            self.assertEqual((7 + 2*overlap)/9, F(43, 45))
