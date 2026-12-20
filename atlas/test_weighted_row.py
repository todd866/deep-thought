"""Exact Fraction checks for weighted row-budget thresholds under fixed excess 250."""
from fractions import Fraction as Q
import unittest

N = 1000
GAMMA = Q(1)
DELTA = Q(1, 2)
EXCESS = Q(250)


def penalty(w, gamma=GAMMA, delta=DELTA):
    return delta * (2 * gamma + w - delta)


def j_star(w, n=N, gamma=GAMMA, delta=DELTA):
    return n * ((n - 1) * gamma * gamma + (gamma - delta) ** 2 + w * (2 * gamma - delta))


def optimal_shift(lost, n=N, delta=DELTA):
    return Q(lost) * delta / (n * n)


def shifted_lower_excess(d, w, shift=None, n=N, gamma=GAMMA, delta=DELTA):
    lost = n - d
    e = optimal_shift(lost, n, delta) if shift is None else shift
    return lost * penalty(w, gamma, delta) + 2 * e * lost * delta - (n * e) ** 2


def grouped_total(d, w, n=N, gamma=GAMMA, delta=DELTA):
    if d == n:
        return j_star(w, n, gamma, delta)
    dedicated = d - 1
    shared = n - d + 1
    dedicated_row = (n - 1) * gamma * gamma + (gamma - delta) ** 2 + w * (2 * gamma - delta)
    shared_row = n * gamma * gamma + w * (2 * gamma)
    return dedicated * dedicated_row + shared * shared_row


def grouped_excess(d, w, n=N, gamma=GAMMA, delta=DELTA):
    if d == n:
        return Q(0)
    return (n - d + 1) * penalty(w, gamma, delta)


def weight_for_k(k):
    return Q(500, k) - Q(3, 2)


class WeightedRowBudgetTest(unittest.TestCase):
    def test_integer_k_sweep_200_to_333(self):
        self.assertGreater(weight_for_k(199), Q(1))
        self.assertLess(weight_for_k(334), Q(0))

        checked = 0
        for k in range(200, 334):
            checked += 1
            w = weight_for_k(k)
            self.assertGreaterEqual(w, Q(0))
            self.assertLessEqual(w, Q(1))

            p = penalty(w)
            self.assertEqual(p, Q(250, k))
            ratio = EXCESS / p
            self.assertEqual(ratio.denominator, 1)
            self.assertEqual(ratio, Q(k))

            d_least = N - k + 1
            d_excluded = N - k
            extra = (Q(k) * DELTA / N) ** 2

            # Shifted lower bound at d = n - k strictly exceeds the excess budget.
            e = optimal_shift(k)
            self.assertGreater(e, Q(0))
            lower_excluded = shifted_lower_excess(d_excluded, w, e)
            self.assertEqual(lower_excluded, k * p + extra)
            self.assertEqual(lower_excluded, EXCESS + extra)
            self.assertGreater(lower_excluded, EXCESS)

            # At d = n - k + 1 the shifted lower bound drops below EXCESS,
            # while the grouped construction hits EXCESS = k * P exactly.
            self.assertLess(shifted_lower_excess(d_least, w), EXCESS)

            grouped_at_least = grouped_excess(d_least, w)
            self.assertEqual(grouped_at_least, k * p)
            self.assertEqual(grouped_at_least, EXCESS)
            self.assertGreater(grouped_excess(d_excluded, w), EXCESS)

            # Check total objective accounting against Jstar(w).
            opt = j_star(w)
            budget = opt + EXCESS
            self.assertEqual(grouped_total(d_least, w), budget)
            self.assertEqual(grouped_total(d_least, w) - opt, k * p)
            self.assertGreater(opt + lower_excluded, budget)

        self.assertEqual(checked, 134)

        # Verify both endpoints of the integer-k family.
        self.assertEqual(weight_for_k(200), Q(1))
        self.assertEqual(penalty(Q(1)), Q(5, 4))
        self.assertEqual(j_star(Q(1)), Q(1000750))
        self.assertEqual(j_star(Q(1)) + EXCESS, Q(1001000))
        self.assertEqual(shifted_lower_excess(800, Q(1)), Q(250) + Q(1, 100))

        w_max_k = weight_for_k(333)
        self.assertEqual(w_max_k, Q(1, 666))
        self.assertEqual(penalty(w_max_k), Q(250, 333))
        self.assertEqual(shifted_lower_excess(667, w_max_k), Q(250) + Q(333, 2000) ** 2)

    def test_half_weight_751_threshold(self):
        w = Q(1, 2)
        p = penalty(w)
        k = EXCESS / p
        self.assertEqual(p, Q(1))
        self.assertEqual(k, Q(250))
        self.assertEqual(weight_for_k(250), w)

        opt = j_star(w)
        total_budget = opt + EXCESS
        self.assertEqual(opt, Q(1000000))
        self.assertEqual(total_budget, Q(1000250))

        d_lower = min(d for d in range(1, N + 1) if shifted_lower_excess(d, w) <= EXCESS)
        d_upper = min(d for d in range(1, N + 1) if grouped_excess(d, w) <= EXCESS)
        self.assertEqual(d_lower, 751)
        self.assertEqual(d_upper, 751)

        lower_750 = shifted_lower_excess(750, w)
        self.assertEqual(lower_750, Q(250) + Q(1, 64))
        self.assertEqual(opt + lower_750, Q(64016001, 64))
        self.assertGreater(opt + lower_750, total_budget)

        self.assertEqual(grouped_excess(751, w), Q(250))
        self.assertEqual(grouped_total(751, w), total_budget)

    def test_shift_maximality_and_monotonicity(self):
        for w in (Q(0), Q(1, 2), Q(1)):
            vals = [shifted_lower_excess(d, w) for d in range(1, N + 1)]
            self.assertEqual(vals[-1], Q(0))
            for prev, nxt in zip(vals, vals[1:]):
                self.assertGreater(prev, nxt)

        for k in (200, 250, 333):
            w = weight_for_k(k)
            e_opt = optimal_shift(k)
            best = shifted_lower_excess(N - k, w, e_opt)
            for alt in (Q(0), e_opt / 2, 2 * e_opt):
                val = shifted_lower_excess(N - k, w, alt)
                self.assertEqual(best - val, (N * (alt - e_opt)) ** 2)
                self.assertGreater(best, val)


if __name__ == "__main__":
    unittest.main()
