"""Check every possible switch branch using exact closed report intervals."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

WORDS = list(product((-1, 1), repeat=3))


def start(u):
    a, b, c = u
    return F(4*a+2*b+c, 7)


def ambiguous(u, v, r):
    lo = max(start(u), start(v))-r
    hi = min(start(u), start(v))+r
    if lo > hi:
        return False
    for branch, possible in ((1, lo < F(2, 7) and hi > F(-2, 7)),
                             (-1, lo <= F(-2, 7) or hi >= F(2, 7))):
        if possible and abs(u[1]-v[1]+branch*(u[2]-v[2])) <= 4*r:
            return True
    return False


class PhaseSequenceTest(TestCase):
    def test_boundary(self):
        pairs = list(combinations(WORDS, 2))
        r = F(3, 7)
        self.assertFalse(any(ambiguous(u, v, r-F(1, 10**8)) for u, v in pairs))
        self.assertTrue(any(ambiguous(u, v, r) for u, v in pairs))

    def test_four_word_span(self):
        for q in range(1, 15):
            for a, b, c in product(range(q+1), repeat=3):
                if a+b+c > q:
                    continue
                vals = sorted(a*x+b*y+c*z for x, y, z in WORDS)
                self.assertLessEqual(7*min(y-x for x, y in zip(vals, vals[3:])), 6*q)
