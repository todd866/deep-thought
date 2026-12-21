"""Exact arithmetic cross-checks of the record-preserving paths."""
from fractions import Fraction as Q
import unittest


def edges(x):
    return [(a-2*b) % 1 for a, b in zip(x, x[1:])]


def slide(x, s):
    return [(a+Q(s)/2**i) % 1 for i, a in enumerate(x)]


class PhaseTravel(unittest.TestCase):
    def test_prefix_and_record(self):
        x = [Q((i**2+2) % 17, 17) for i in range(67)]
        y = [(a+Q((-1)**i, 3)) % 1 for i, a in enumerate(x)]
        self.assertEqual(edges(x), edges(y))
        for n in range(65):
            s = Q((-2)**n, 3)
            z = slide(x, s)
            self.assertEqual(z[:n+1], y[:n+1])
            self.assertEqual((z[n+1]-y[n+1]) % 1, Q(1, 2))
            for t in (Q(1, 7), Q(1, 2), 1):
                self.assertEqual(edges(slide(x, t*s)), edges(x))

    def test_shortest(self):
        # Endpoints matching the last coordinate differ by multiples of 2^n.
        for n in range(65):
            goal = Q((-1)**n, 3) % 1
            candidates = [(goal+k)*2**n for k in range(-5, 6)]
            self.assertEqual(min(map(abs, candidates)), Q(2**n, 3))
