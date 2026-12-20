"""Exact checks for cross-family direction margin under bounded sign flips."""
from fractions import Fraction
from itertools import combinations
import math
import unittest


def family(amps, m, sign):
    return [tuple((-sign if i in f else sign) * a for i, a in enumerate(amps))
            for r in range(min(m, len(amps)) + 1) for f in combinations(range(len(amps)), r)]


def sq_dist(u, v):
    return sum(((x - y) * (x - y) for x, y in zip(u, v)), Fraction(0))


def witness_pair(amps, m):
    order = sorted(range(len(amps)), key=lambda i: amps[i] * amps[i], reverse=True)
    cancel = order[:min(len(amps), 2 * m)]
    s, t = set(cancel[:m]), set(cancel[m:])
    return (tuple(-a if i in s else a for i, a in enumerate(amps)),
            tuple(a if i in t else -a for i, a in enumerate(amps)))


class DirectionMarginTest(unittest.TestCase):
    def check_case(self, amps, m, expected=None):
        plus, minus = family(amps, m, 1), family(amps, m, -1)
        count = sum(math.comb(len(amps), r) for r in range(min(m, len(amps)) + 1))
        self.assertEqual((len(plus), len(minus)), (count, count))
        margin = sum(sorted(a * a for a in amps)[:max(len(amps) - 2 * m, 0)], Fraction(0))
        if expected is not None:
            self.assertEqual(margin, expected)
        self.assertEqual(min(sq_dist(x, y) for x in plus for y in minus) / 4, margin)
        x, y = witness_pair(amps, m)
        self.assertTrue(x in plus and y in minus and sq_dist(x, y) / 4 == margin)
        mid = tuple((u + v) / 2 for u, v in zip(x, y))
        self.assertEqual((sq_dist(x, mid), sq_dist(y, mid), x == y), (margin, margin, margin == 0))
        for q in (mid, (Fraction(0),) * len(amps), x, y, (mid[0] + Fraction(1, 5),) + mid[1:]):
            self.assertEqual(sq_dist(x, q) + sq_dist(y, q), 2 * margin + 2 * sq_dist(q, mid))
            self.assertEqual(max(sq_dist(x, q), sq_dist(y, q)) == margin, q == mid)
        return mid

    def test_exhaustive_heterogeneous_and_zeros(self):
        for n in range(1, 8):
            het = tuple(Fraction((-1) ** i * (2 * i + 1), i + 2) for i in range(n))
            zeros = tuple(Fraction(0) if i % 2 == 0 else Fraction(i + 2, 3) for i in range(n))
            for amps in (het, zeros):
                for m in range(n + 1):
                    self.check_case(amps, m)

    def test_equal_weak_signals(self):
        strong, weak = Fraction(11, 2), Fraction(1, 4)
        for n in range(1, 8):
            for m in range(n + 1):
                self.check_case((weak,) * n, m, max(n - 2 * m, 0) * weak * weak)
                if 2 * m <= n:
                    amps = (strong,) * (2 * m) + (weak,) * (n - 2 * m)
                    mid = self.check_case(amps, m, (n - 2 * m) * weak * weak)
                    self.assertEqual(mid[2 * m:], (Fraction(0),) * (n - 2 * m))


if __name__ == "__main__":
    unittest.main()
