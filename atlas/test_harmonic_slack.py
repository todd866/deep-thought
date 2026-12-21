"""Optimise the actual order statistic over every linear segment."""
from fractions import Fraction
from itertools import combinations
import unittest


def margins(d):
    taps = [2**i for i in range(d+1)]
    # Each triangle changes slope at k/(2h). Two triangles cross only
    # where their signed phases agree or are opposite modulo one.
    den = {2*h for h in taps}
    for a, b in combinations(taps, 2):
        den.update([b-a, b+a])
    best = [Fraction(0)] * len(taps)
    for n in den:
        for k in range(n//2 + 1):
            residues = [(h*k) % n for h in taps]
            scores = sorted((min(r, n-r) for r in residues), reverse=True)
            for s, score in enumerate(scores):
                best[s] = max(best[s], Fraction(score, n))
    return best


class HarmonicSlack(unittest.TestCase):
    def test_envelope(self):
        for d in range(1, 11):
            best = margins(d)
            for s in range(1, d+1):
                n = 2**(d//s)
                self.assertEqual(best[s], Fraction(n, 2*(n+1)), (d, s))

    def test_six(self):
        self.assertEqual(margins(5), [Fraction(1, 2), Fraction(16, 33),
                                      Fraction(2, 5)] + [Fraction(1, 3)]*3)
