"""Enumerate all offsets and both orientations independently of the frame decoder."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import unittest

from test_circular_order import build_trace


def optimum(n):
    m = n // 2
    return Fraction(1, 2) + Fraction(comb(2*m, m), 2**(2*m+1)) - Fraction(1, 2**n)


class DirectionOdds(unittest.TestCase):
    def test_linear_presentations(self):
        for n in range(1, 12):
            fair = Counter()
            neutral = Counter()
            expected = {}
            for bits in product((0, 1), repeat=n-1):
                h = sum(bits)+1
                trace = build_trace(bits)
                for k in range(len(trace)):
                    view = trace[k:] + trace[:k]
                    fair[view] += 1
                    neutral[view] += Fraction(1, h)
                    expected[view] = Fraction(h, n) if h < n else Fraction(1, 2)
            self.assertEqual(set(neutral.values()), {1})
            for v, hits in fair.items():
                self.assertEqual(Fraction(hits, hits + fair[v[::-1]]), expected[v])
                self.assertEqual(neutral[v], neutral[v[::-1]])
            wins = sum(max(fair[v], fair[v[::-1]]) for v in fair)
            self.assertEqual(Fraction(wins, 2*sum(fair.values())), optimum(n))

    def test_binomial(self):
        for n in range(1, 101):
            wins = sum(comb(n, h)*max(h, n-h) for h in range(n+1)) - n
            self.assertEqual(Fraction(wins, n*2**n), optimum(n))
        self.assertEqual(optimum(40), Fraction(618679078297, 1099511627776))


if __name__ == "__main__":
    unittest.main()
