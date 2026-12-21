"""Forward gates, balanced preimages and finite-resolution witnesses."""
from collections import Counter
from fractions import Fraction
from itertools import product
import unittest


def gate(w, r, j, k):
    if j >= k:
        return w, r, j
    bit = w.bit_count() % 2
    return w ^ (bit ^ r), bit, j


class TestSpectrum(unittest.TestCase):
    def test_all_levels(self):
        for n in range(1, 6):
            for m in range(1, 13):
                for k in range(m+1):
                    out = Counter()
                    for s in product(range(2**n), range(2), range(m)):
                        y = gate(*s, k)
                        self.assertEqual(gate(*y, k), s)
                        out[y[0]] += (1, 4)[s[1]]
                    for w in out:
                        self.assertEqual(out[w]-5*m, 3*k*(-1)**(1+w.bit_count()))
                        for i in range(n):
                            self.assertEqual(out[w]+out[w ^ (1 << i)], 10*m)

    def test_exhaustive_two_visible_bits(self):
        for m in range(1, 6):
            gains = set()
            for c in product(range(-m, m+1), repeat=4):
                if sum(c) or any(c[0]+c[i] for i in (1, 2)):
                    continue
                self.assertEqual(c, (c[0], -c[0], -c[0], c[0]))
                gains.add(Fraction(abs(c[0]), m))
            self.assertEqual(gains, {Fraction(k, m) for k in range(m+1)})

    def test_resolution(self):
        for m in range(1, 100):
            gap = min(abs(Fraction(k, m)-Fraction(1, 3)) for k in range(m+1))
            self.assertEqual(gap, 0 if m % 3 == 0 else Fraction(1, 3*m))
