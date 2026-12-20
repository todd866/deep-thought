"""Worst-case squared future cosine error for partial-sine phase forecasting."""
from itertools import combinations, product
import math
import unittest


def select_measured(thetas, k):
    order = sorted(range(len(thetas)), key=lambda i: math.sin(thetas[i]) ** 2, reverse=True)
    return frozenset(order[:k])


def predict_cosines(phases, thetas, measured):
    return [math.cos(p) * math.cos(t) - (math.sin(p) * math.sin(t) if i in measured else 0.0)
            for i, (p, t) in enumerate(zip(phases, thetas))]


def sq_error(phases, thetas, measured):
    preds = predict_cosines(phases, thetas, measured)
    return sum((math.cos(p + t) - q) ** 2 for p, t, q in zip(phases, thetas, preds))


def worst_bound(thetas, k):
    return sum(sorted(math.sin(t) ** 2 for t in thetas)[: len(thetas) - k])


def worst_phases(n, measured, sign=1.0):
    return [0.37 * (i + 1) if i in measured else sign * (math.pi / 2) for i in range(n)]


class PhaseForecastTest(unittest.TestCase):
    def check_case(self, thetas, k, steps=None):
        n, measured, bound = len(thetas), select_measured(thetas, k), worst_bound(thetas, k)
        p_pos, p_neg = worst_phases(n, measured, 1.0), worst_phases(n, measured, -1.0)
        for phases in (p_pos, p_neg):
            self.assertAlmostEqual(sq_error(phases, thetas, measured), bound, places=12)
        for i in range(n):
            self.assertAlmostEqual(math.cos(p_pos[i]), math.cos(p_neg[i]), places=12)
            if i in measured:
                self.assertAlmostEqual(math.sin(p_pos[i]), math.sin(p_neg[i]), places=12)
        gap = sum((0.5 * (math.cos(a + t) - math.cos(b + t))) ** 2 for a, b, t in zip(p_pos, p_neg, thetas))
        self.assertAlmostEqual(gap, bound, places=12)
        top = sum(sorted((math.sin(t) ** 2 for t in thetas), reverse=True)[:k])
        for sub in combinations(range(n), k):
            s = frozenset(sub)
            err = sq_error(worst_phases(n, s), thetas, s)
            if abs(sum(math.sin(thetas[i]) ** 2 for i in s) - top) < 1e-12:
                self.assertAlmostEqual(err, bound, places=12)
            else:
                self.assertGreater(err, bound + 1e-12)
        if steps:
            grid = [2.0 * math.pi * m / steps for m in range(steps)]
            worst = max(sq_error(ph, thetas, measured) for ph in product(grid, repeat=n))
            self.assertAlmostEqual(worst, bound, places=12)

    def test_heterogeneous(self):
        cases = (((0.2, 0.75, 1.45), 12), ((0.0, 0.4, 1.1, math.pi / 2), 8),
                 ((-1.9, 0.0, 0.35, 1.25, math.pi, -math.pi / 2), None))
        for thetas, steps in cases:
            for k in range(len(thetas) + 1):
                self.check_case(thetas, k, steps)

    def test_ties(self):
        t = 0.6
        for thetas in ((t, math.pi - t, -t, math.pi + t), (0.3, math.pi - 0.3, 1.2, -1.2)):
            for k in range(len(thetas) + 1):
                self.check_case(thetas, k, steps=8)

    def test_endpoints_k_zero_and_n(self):
        thetas = (0.15, 0.9, 1.5, -0.7)
        self.check_case(thetas, 0, steps=8)
        self.check_case(thetas, len(thetas), steps=8)
        self.assertAlmostEqual(worst_bound(thetas, 0), sum(math.sin(t) ** 2 for t in thetas), places=12)
        self.assertEqual(worst_bound(thetas, len(thetas)), 0.0)
        self.check_case((0.0, math.pi, -math.pi), 0, steps=12)
        for k in (0, 1):
            self.check_case((0.85,), k, steps=24)


if __name__ == "__main__":
    unittest.main()
