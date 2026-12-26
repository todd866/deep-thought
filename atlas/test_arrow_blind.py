"""Independent enumeration of closed loops and stationary open clips."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

WORDS = ('01011100010', '011011100010')


def open_law(n):
    counts = Counter()
    r = 1+(n+9)//11
    for t in product(WORDS, repeat=r):
        s = ''.join(t)
        for i in range(len(t[0])):
            counts[s[i:i+n]] += 1
    return {s: F(c, 23*2**(r-1)) for s, c in counts.items()}


def closed_law(n):
    counts = Counter()
    for r in range(1, (n+10)//11+1):
        for t in product(WORDS, repeat=r):
            s = ''.join(t)
            if n-1 <= len(s) <= n+10:
                # Each rooted bit walk occurs r times over ordered word
                # tuples and offsets, including tuples with rotational symmetry.
                w = F(1 if len(s) == n-1 else 2, 23*r*2**r)
                for i in range(len(s)):
                    counts[(s+s)[i:i+n]] += w
    return counts


class Blind(unittest.TestCase):
    def test_mixture(self):
        for n in [*range(2, 53), 64, 79, 99]:
            self.assertEqual(open_law(n), closed_law(n), n)

    def test_overlap(self):
        for n in (25, 48, 77, 115):
            for w in open_law(n):
                for d in range(1, n):
                    if w[d:] == w[:-d]:
                        self.assertEqual(w, (w[:d]*(1+n//d))[:n])

    def test_bound(self):
        self.assertLess(F(24, 2**12), F(6, 1000))


if __name__ == '__main__':
    unittest.main()
