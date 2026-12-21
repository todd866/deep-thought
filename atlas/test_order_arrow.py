"""Check literal reversal of lists rather than the encoded comparison relation."""
from collections import Counter
from itertools import product
from math import log2
import unittest


def population(n, odds):
    out = Counter()
    for bits in product(range(2), repeat=n):
        word = tuple(2*i+(bit ^ j) for i, bit in enumerate(bits) for j in range(2))
        for direction in (0, 1):
            out[word[::-1] if direction else word] += odds if (sum(bits)+direction) % 2 else 1
    return out


def bit(word):
    backward = word[0] > 1
    forward = word[::-1] if backward else word
    return (backward + sum(i % 2 for i in forward[::2])) % 2


def drop(hist, label):
    out = Counter()
    for w, count in hist.items():
        out[tuple(a for a in w if a != label)] += count
    return out


class Arrow(unittest.TestCase):
    def test_distributions(self):
        for n, odds in product(range(2, 9), (1, 3, 99, 999999)):
            f = population(n, odds)
            r = {w[::-1]: c for w, c in f.items()}
            neutral = population(n, 1)
            self.assertEqual(len(f), 2**(n+1))
            self.assertEqual(sum(f.values()), 2**n * (odds+1))
            for i in range(2*n):
                u = drop(f, i)
                self.assertEqual(u, drop(r, i))
                self.assertEqual(u, {w: mass*(odds+1)//2 for w, mass in drop(neutral, i).items()})
            p = odds/(1+odds)
            hits = sum(c for w, c in f.items() if bit(w))
            self.assertEqual(hits/sum(f.values()), p)
            for w in f:
                self.assertNotEqual(bit(w), bit(w[::-1]))
            divergence = sum(c * log2(c/r[w]) for w, c in f.items())/sum(f.values())
            self.assertAlmostEqual(divergence, (2*p-1)*log2(odds))
            budget = sum(c*log2(c*len(f)/sum(f.values())) for c in f.values())/sum(f.values())
            self.assertLessEqual(budget, 1)
