"""Exact closed interval solver. Angles in degrees throughout."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
import unittest

DIVERSE = (3, 5, 7, 11, 13, 32)
DYADIC = (1, 2, 4, 8, 16, 32)


def bad_intervals(taps, error):
    # Differences indistinguishable by at least one surviving pair.
    # At 0 and 360 the circle has already been cut inside the bad set.
    width = 2*Q(error)
    assert 0 <= width <= 180
    spans = {h: [(max(0, (360*k-width)/h), min(360, (360*k+width)/h))
                 for k in range(h+1)] for h in taps}
    bad = []
    for a, b in combinations(taps, 2):
        for l, r in spans[a]:
            for u, v in spans[b]:
                if max(l, u) <= min(r, v):
                    bad.append((max(l, u), min(r, v)))
    merged = []
    for l, r in sorted(bad):
        if merged and l <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], r))
        else:
            merged.append((l, r))
    return merged


def best(taps, error):
    # Largest safe gap, half for optimally centred separation and
    # another half because either hypothesis can drift toward the other.
    bad = bad_intervals(taps, error)
    return max(((Q(l-r)/4, Q(r+l)/2) for (_, r), (l, _) in zip(bad, bad[1:])),
               default=(0, None))


class JointNoise(unittest.TestCase):
    def test_pairs(self):
        for a, b in combinations(range(1, 18), 2):
            if gcd(a, b) == 1:
                onset = Q(180, a+b)
                for e in (0, onset/2, onset-Q(1, 1000)):
                    self.assertEqual(best((a, b), e)[0], 90-e/b)
                self.assertLess(best((a, b), onset)[0], 90-onset/b)

    def test_jump(self):
        self.assertEqual(best(DIVERSE, Q(399, 100)), (Q(44601, 500), 180))
        self.assertEqual(bad_intervals(DIVERSE, 4),
                         [(0, Q(8, 5)), (56, 56), (304, 304), (Q(1792, 5), 360)])
        self.assertEqual(best(DIVERSE, 4), (62, 180))
        self.assertEqual(best(DYADIC, 0)[0], Q(45, 8))

    def test_ranking_reverses(self):
        alternative = (1, 3, 5, 7, 11, 32)
        self.assertGreater(best(DIVERSE, 3)[0], best(alternative, 3)[0])
        self.assertLess(best(DIVERSE, 4)[0], best(alternative, 4)[0])
        self.assertEqual(best(alternative, 4)[0], Q(266, 3))
        self.assertEqual(best(DIVERSE, 5)[0], 17)

    def test_unbounded_bandwidth_family(self):
        for n in [*range(36), 100, 1000]:
            b = 4*n + 5
            onset = Q(180, b+4)
            for e in (0, onset/2, onset*Q(999, 1000)):
                self.assertEqual(best((4, b), e)[0], 90-Q(e)/b)
            actual = best((4, b), onset)[0]
            self.assertEqual(actual, 90-Q(180*(n+2), b+4))
            self.assertLess(actual, 60)
