"""Shared vs horizon-specific sine sensors for multi-horizon phase forecasting."""
from itertools import combinations
import math
import unittest


def horizon_error(omegas, t, measured):
    return sum(math.sin(w * t) ** 2 for i, w in enumerate(omegas) if i not in measured)


def separately_optimal(omegas, horizons, k):
    subsets = [frozenset(s) for s in combinations(range(len(omegas)), k)]
    return [min(horizon_error(omegas, t, s) for s in subsets) for t in horizons]


def shared_optimal(omegas, horizons, k):
    subsets = [frozenset(s) for s in combinations(range(len(omegas)), k)]
    return min(max(horizon_error(omegas, t, s) for t in horizons) for s in subsets)


class SharedForecastTest(unittest.TestCase):
    def check_witnesses(self, omegas, horizons, k):
        for sub in combinations(range(len(omegas)), k):
            s = frozenset(sub)
            p_pos = [0.37 * (i + 1) if i in s else math.pi / 2 for i in range(len(omegas))]
            p_neg = [0.37 * (i + 1) if i in s else -math.pi / 2 for i in range(len(omegas))]
            for i in range(len(omegas)):
                self.assertAlmostEqual(math.cos(p_pos[i]), math.cos(p_neg[i]), places=12)
                if i in s:
                    self.assertAlmostEqual(math.sin(p_pos[i]), math.sin(p_neg[i]), places=12)
            for t in horizons:
                gap = sum((0.5 * (math.cos(a + w * t) - math.cos(b + w * t))) ** 2
                          for a, b, w in zip(p_pos, p_neg, omegas))
                self.assertAlmostEqual(gap, horizon_error(omegas, t, s), places=12)

    def test_two_oscillator_one_sensor(self):
        omegas, horizons = (math.pi / 2, math.pi / 4), (1, 2)
        sep = separately_optimal(omegas, horizons, 1)
        self.assertAlmostEqual(sep[0], 0.5, places=12)
        self.assertAlmostEqual(sep[1], 0.0, places=12)
        self.assertAlmostEqual(shared_optimal(omegas, horizons, 1), 1.0, places=12)
        self.check_witnesses(omegas, horizons, 1)

    def test_octal_scale_separation(self):
        cap = math.pi ** 2 / 252
        for n in range(2, 9):
            omegas = tuple(math.pi / (2 * 8 ** i) for i in range(n))
            horizons = tuple(8 ** j for j in range(n))
            sep = separately_optimal(omegas, horizons, 1)
            shared = shared_optimal(omegas, horizons, 1)
            self.assertGreaterEqual(shared, 1.0)
            self.assertLessEqual(max(sep), cap)
            for t, e in zip(horizons, sep):
                tail = sum(sorted(math.sin(w * t) ** 2 for w in omegas)[: n - 1])
                self.assertAlmostEqual(e, tail, places=12)
            self.check_witnesses(omegas, horizons, 1)
            for k in range(n + 1):
                s_shr = shared_optimal(omegas, horizons, k)
                self.assertLessEqual(max(separately_optimal(omegas, horizons, k)), s_shr + 1e-12)
                if k < n:
                    self.assertGreaterEqual(s_shr, 1.0)
                else:
                    self.assertEqual(s_shr, 0.0)


if __name__ == "__main__":
    unittest.main()
