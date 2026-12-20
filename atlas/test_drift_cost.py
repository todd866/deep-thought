"""Checks for optimal forecast risk, drift sensitivity, and hidden drift."""
from itertools import combinations, product
import math
import random
import unittest

DS = (0.0, 0.05, 0.25, 0.6, math.pi / 4, 1.2, math.pi / 2)


def risk(thetas, k):
    return sum(sorted(math.sin(t) ** 2 for t in thetas)[: len(thetas) - k])


def sq_error(phases, thetas, measured):
    return sum((math.cos(p + t) - (math.cos(p) * math.cos(t) - (math.sin(p) * math.sin(t) if i in measured else 0.0))) ** 2
               for i, (p, t) in enumerate(zip(phases, thetas)))


class DriftCostTest(unittest.TestCase):
    def test_optimal_forecast_risk(self):
        grid = [2.0 * math.pi * m / 8 for m in range(8)]
        for thetas in ((0.2, 0.75, 1.45), (0.0, 0.4, 1.1, math.pi / 2), (0.6, math.pi - 0.6, -0.6)):
            n = len(thetas)
            order = sorted(range(n), key=lambda i: math.sin(thetas[i]) ** 2, reverse=True)
            for k in range(n + 1):
                opt, target = frozenset(order[:k]), risk(thetas, k)
                self.assertAlmostEqual(max(sq_error(ph, thetas, opt) for ph in product(grid, repeat=n)), target, places=12)
                for sub in combinations(range(n), k):
                    s = frozenset(sub)
                    p_pos = [0.3 if i in s else math.pi / 2 for i in range(n)]
                    p_neg = [0.3 if i in s else -math.pi / 2 for i in range(n)]
                    err = sq_error(p_pos, thetas, s)
                    self.assertGreaterEqual(err + 1e-12, target)
                    gap = sum((0.5 * (math.cos(a + t) - math.cos(b + t))) ** 2 for a, b, t in zip(p_pos, p_neg, thetas))
                    self.assertAlmostEqual(err, gap, places=12)

    def test_risk_drift_bound_and_sharpness(self):
        rng = random.Random(20261220)
        for d in DS:
            for n in (1, 3, 5):
                for k in range(n + 1):
                    bound = (n - k) * math.sin(d)
                    start = (math.pi / 4 - d / 2,) * n
                    shifted = tuple(t + d for t in start)
                    self.assertAlmostEqual(risk(shifted, k) - risk(start, k), bound, places=12)
                    self.assertAlmostEqual(risk(start, k) - risk(shifted, k), -bound, places=12)
                    for trial in range(40):
                        old = [rng.uniform(-math.pi, math.pi) for _ in range(n)]
                        new = [t + (rng.choice((-d, 0.0, d)) if trial < 10 else rng.uniform(-d, d)) for t in old]
                        self.assertLessEqual(abs(risk(new, k) - risk(old, k)), bound + 1e-12)

    def test_common_sign_after_recording(self):
        n = 8
        phases = [math.pi / 2] * n
        for d in DS:
            for k in range(n + 1):
                for shift in (d, -d):
                    known = sq_error(phases, [shift] * n, range(k))
                    hidden = sum((math.cos(p + shift) - math.cos(p) * math.cos(d)) ** 2
                                 for p in phases)
                    self.assertAlmostEqual(hidden - known, k * math.sin(d) ** 2)

    def test_hidden_drift_estimator(self):
        phases = [2.0 * math.pi * m / 64 for m in range(65)]
        for d in DS:
            drifts = [d * (2.0 * j / 40 - 1.0) for j in range(41)]
            cap = math.sin(d) ** 2
            worst = max((math.cos(ph + dr) - math.cos(ph) * math.cos(d)) ** 2 for ph in phases for dr in drifts)
            self.assertLessEqual(worst, cap + 1e-12)
            self.assertAlmostEqual(worst, cap, places=12)
            self.assertAlmostEqual((0.5 * (math.cos(math.pi / 2 - d) - math.cos(math.pi / 2 + d))) ** 2, cap, places=12)
            for dr in (-d, d):
                self.assertAlmostEqual((math.cos(math.pi / 2 + dr) - math.cos(math.pi / 2) * math.cos(d)) ** 2, cap, places=12)


if __name__ == "__main__":
    unittest.main()
