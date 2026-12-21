"""Enumerate gate outputs with explicit idle bits and cyclic hidden tapes."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import unittest


def words(t):
    return product((0, 1), repeat=t)


def visible(counts, t):
    out = Counter()
    for path, mass in counts.items():
        for noise in words(t):
            out[tuple(s or y for s, y in zip(path, noise))] += mass
    return out


def invert(out, t):
    def probe(s, y):
        return (2*y-1) if s else 2*(1-y)
    return Counter({s: Fraction(sum(v*prod(map(probe, s, y)) for y, v in out.items()), 2**t)
                    for s in words(t)})


class TestHistory(unittest.TestCase):
    def test_inverse(self):
        for t in range(1, 7):
            paths = Counter({s: (i*i+3*i+5) % 11 for i, s in enumerate(words(t))})
            self.assertEqual(invert(visible(paths, t), t), paths)

    def test_horizon(self):
        for b, a in ((2, 1), (3, 1), (3, 2), (5, 2)):
            for t in range(1, 5):
                paths = Counter()
                for x in product(range(b), repeat=t):
                    start = x
                    seq = []
                    for _ in range(t):
                        seq.append(int(x[0] < a))
                        x = x[1:]+x[:1]
                    self.assertEqual(start, x)
                    paths[tuple(seq)] += 1
                out = visible(paths, t)
                for y in words(t):
                    self.assertEqual(out[y], prod(b+a if v else b-a for v in y))
                self.assertEqual(invert(out, t), paths)

    def test_hidden_reuse(self):
        for t in range(1, 6):
            reused = Counter({(0,)*t: 2, (1,)*t: 1})
            out = visible(reused, t)
            observed = Fraction(sum(v*prod(2*b-1 for b in y) for y, v in out.items()),
                                sum(out.values()))
            self.assertEqual(observed, Fraction(1, 3))
            self.assertEqual(observed == Fraction(1, 3)**t, t == 1)
