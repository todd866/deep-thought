"""Exact Fraction checks for the full curvature cost lower bound."""
from fractions import Fraction as Q
import unittest


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def norm2(v):
    return dot(v, v)


def lower_bound(n, gamma, total_h):
    root_n = 1 << (n // 2)
    assert root_n * root_n == 1 << n
    return 2 * gamma * n * root_n + 2 * (1 - Q(1, root_n)) * total_h


def orthogonal_table(n, gamma, scales):
    u = [[scales[i] if j == i else Q(0) for j in range(n)] for i in range(n)]
    v = [
        [gamma / scales[j] if (x >> j) & 1 else -gamma / scales[j] for j in range(n)]
        for x in range(1 << n)
    ]
    h2 = [[Q(0)] * n for _ in range(1 << n)]
    return u, v, h2


def grouped_table(groups, d, gamma, a):
    n = len(groups)
    u = [[a if c == g else Q(0) for c in range(d)] for g in groups]
    v, h2 = [], []
    step = gamma / a
    for x in range(1 << n):
        pos = [False] * d
        for i, g in enumerate(groups):
            if (x >> i) & 1:
                pos[g] = True
        v.append([step if p else -step for p in pos])
        h2.append([2 * gamma if (not ((x >> i) & 1) and pos[g]) else Q(0) for i, g in enumerate(groups)])
    return u, v, h2


class FullCurvatureTest(unittest.TestCase):
    def check_table(self, u, v, h2, gamma, exact_margin=False):
        n, N = len(u), 1 << len(u)
        self.assertEqual((len(v), len(h2)), (N, N))
        for x, (vx, hx) in enumerate(zip(v, h2)):
            for i, (ui, hij) in enumerate(zip(u, hx)):
                self.assertGreaterEqual(hij, 0)
                k = dot(ui, vx) - hij
                if (x >> i) & 1:
                    self.assertEqual(k, gamma) if exact_margin else self.assertGreaterEqual(k, gamma)
                else:
                    self.assertEqual(k, -gamma) if exact_margin else self.assertLessEqual(k, -gamma)
        u_cost = sum((norm2(ui) for ui in u), Q(0))
        v_cost = sum((norm2(vx) for vx in v), Q(0))
        total_h = sum((sum(hx, Q(0)) for hx in h2), Q(0))
        cost = u_cost + v_cost + 2 * total_h
        lb = lower_bound(n, gamma, total_h)
        self.assertGreaterEqual(cost, lb)
        return cost, total_h, lb, u_cost, v_cost

    def test_balanced_orthogonal_optimum_and_scaling(self):
        for n in (2, 4, 6, 8):
            s = Q(1 << (n // 2))
            gamma, a = s, s
            self.assertEqual(a * a, gamma * s)
            cost, total_h, lb, u_cost, v_cost = self.check_table(*orthogonal_table(n, gamma, [a] * n), gamma, True)
            self.assertEqual((total_h, u_cost, v_cost, cost), (0, gamma * n * s, gamma * n * s, lb))
            for factor in (Q(1, 2), Q(2, 3), Q(3, 2), Q(2)):
                a_s = a * factor
                c_s, h_s, lb_s, _, _ = self.check_table(*orthogonal_table(n, gamma, [a_s] * n), gamma, True)
                self.assertEqual(h_s, 0)
                self.assertEqual(c_s, n * a_s * a_s + n * (1 << n) * (gamma / a_s) ** 2)
                self.assertGreater(c_s, lb_s)
            mixed = [a * (Q(1, 2) if i == 0 else Q(1)) for i in range(n)]
            c_m, h_m, lb_m, _, _ = self.check_table(*orthogonal_table(n, gamma, mixed), gamma, True)
            self.assertEqual(h_m, 0)
            self.assertGreater(c_m, lb_m)

    def test_grouped_construction_and_strict_lower_when_d_lt_n(self):
        for n in (2, 4, 6, 8):
            s, N = Q(1 << (n // 2)), 1 << n
            gamma = s
            opt = lower_bound(n, gamma, Q(0))
            c_full, h_full, lb_full, _, _ = self.check_table(*grouped_table(list(range(n)), n, gamma, s), gamma, True)
            self.assertEqual((h_full, c_full, lb_full), (0, opt, opt))
            for d in range(1, n):
                parts = {tuple(i % d for i in range(n)), tuple(min(i, d - 1) for i in range(n))}
                for groups in sorted(parts):
                    counts = [groups.count(c) for c in range(d)]
                    expected_h = gamma * N * sum((m * (1 - Q(1, 1 << (m - 1))) for m in counts), Q(0))
                    for a in (s / 2, s, 2 * s):
                        cost, total_h, lb, _, _ = self.check_table(*grouped_table(groups, d, gamma, a), gamma, True)
                        self.assertEqual(total_h, expected_h)
                        self.assertGreater(total_h, 0)
                        self.assertGreater(lb, opt)
                        self.assertGreater(cost, lb)


if __name__ == "__main__":
    unittest.main()
