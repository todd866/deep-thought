"""Exact Fraction checks for strict budget dimension equality."""
from fractions import Fraction as Q
import unittest

GAMMA, DELTA = Q(1), Q(2)
WS = (Q(0), Q(1), Q(2))


def optimum(n, w):
    s = max(GAMMA - DELTA, -w / 2)
    return n * ((n - 1) * GAMMA**2 + s**2 + w * (GAMMA + s))


def min_d_strict_lower(n, excess, L2):
    return min(d for d in range(1, n + 1) if (n - d) * L2 < excess)


def min_d_grouped(n, excess, L2):
    return min(d for d in range(1, n + 1) if (n - d + 1) * L2 <= excess)


class StrictBudgetTest(unittest.TestCase):
    def test_strict_budget_sweep(self):
        cases = 0
        for n in range(4, 26):
            for w in WS:
                L = min(DELTA, GAMMA + w / 2)
                self.assertEqual(L, 1 + w / 2)
                L2, opt = L * L, optimum(n, w)
                for k in range(1, n + 1):
                    cases += 1
                    excess, want = k * L2, n - k + 1
                    budget = opt + excess
                    self.assertEqual(min_d_strict_lower(n, excess, L2), want)
                    self.assertEqual(min_d_grouped(n, excess, L2), want)
                    self.assertLess(opt + (n - want) * L2, budget)
                    self.assertEqual(opt + (n - want + 1) * L2, budget)
                    if want > 1:
                        self.assertEqual(opt + (n - (want - 1)) * L2, budget)
        self.assertEqual(cases, 319 * len(WS))

    def test_thousand_question_scale(self):
        n, w, k = 1000, Q(1), 100
        L = min(DELTA, GAMMA + w / 2)
        L2, opt = L * L, optimum(n, w)
        excess = k * L2
        budget = opt + excess
        self.assertEqual((L, opt, excess, budget), (Q(3, 2), Q(999750), Q(225), Q(999975)))
        self.assertEqual(min_d_strict_lower(n, excess, L2), 901)
        self.assertEqual(min_d_grouped(n, excess, L2), 901)
        self.assertEqual(opt + (n - 900) * L2, budget)
        self.assertLess(opt + (n - 901) * L2, budget)
        self.assertEqual(opt + (n - 901 + 1) * L2, budget)


if __name__ == "__main__":
    unittest.main()
