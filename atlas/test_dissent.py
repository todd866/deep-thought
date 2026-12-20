"""Exact checks for quarter-turn dissent shrinkage and cyclic-shift lower bounds."""
from fractions import Fraction
from itertools import combinations
import math
import random
import unittest


def patterns(n, m):
    return [tuple(-1 if i in rev else 1 for i in range(n))
            for r in range(m + 1) for rev in combinations(range(n), r)]


def sq_error(target, pred):
    return sum((Fraction(t) - q) ** 2 for t, q in zip(target, pred))


class DissentTest(unittest.TestCase):
    def test_quarter_turn_targets(self):
        p, d = -math.pi / 2, math.pi / 2
        self.assertAlmostEqual(math.cos(p), 0.0, places=12)
        for sign in (1, -1):
            self.assertAlmostEqual(math.cos(p + sign * d), sign, places=12)

    def test_shrink_worst_case(self):
        for n in range(1, 9):
            for m in range(n // 2 + 1):
                shrink, bound = 1 - Fraction(2 * m, n), Fraction(4 * m * (n - m), n)
                pats = patterns(n, m)
                self.assertEqual(len(pats), sum(math.comb(n, r) for r in range(m + 1)))
                errs = [sq_error(pat, (shrink,) * n) for pat in pats]
                self.assertEqual(max(errs), bound)
                for pat, err in zip(pats, errs):
                    self.assertLessEqual(err, bound)
                    if pat.count(-1) == m:
                        self.assertEqual(err, bound)
                self.assertEqual(max(sq_error(pat, (Fraction(1),) * n) for pat in pats), Fraction(4 * m))

    def test_cyclic_shift_lower_bound(self):
        rng = random.Random(20261220)
        for n in range(1, 9):
            for m in range(n // 2 + 1):
                shrink, bound = 1 - Fraction(2 * m, n), Fraction(4 * m * (n - m), n)
                bases = {(-1,) * m + (1,) * (n - m), (-1, 1) * m + (1,) * (n - 2 * m)}
                preds = [(shrink,) * n, (Fraction(1),) * n, (Fraction(0),) * n,
                         (Fraction(-1),) * n, tuple(Fraction(i, n) for i in range(n))]
                preds += [tuple(Fraction(rng.randint(-9, 9), rng.randint(1, 6))
                                for _ in range(n)) for _ in range(25)]
                for base in bases:
                    shifts = [base[k:] + base[:k] for k in range(n)]
                    self.assertTrue(all(s.count(-1) == m for s in shifts))
                    for pred in preds:
                        shift_errs = [sq_error(s, pred) for s in shifts]
                        avg = sum(shift_errs) / n
                        excess = sum((q - shrink) ** 2 for q in pred)
                        self.assertEqual(avg, bound + excess)
                        self.assertGreaterEqual(avg, bound)
                        self.assertEqual(avg == bound, pred == (shrink,) * n)
                        self.assertGreaterEqual(max(shift_errs), bound)


if __name__ == "__main__":
    unittest.main()
