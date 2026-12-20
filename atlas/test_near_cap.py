"""Exact Fraction checks for near-cap direct-score and correction bounds."""
from fractions import Fraction as Q
import unittest

GAMMA = Q(1)
EPSILONS = (Q(0), Q(1, 100))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def build_instance(n, d, eps, gamma=GAMMA):
    """Build dedicated/shared axes, alternating shared kernel vector, and x/y witnesses."""
    dedicated = d - 1
    shared = n - dedicated
    even_shared = shared - (shared % 2)

    u = [
        [Q(1 if c == i else 0) for c in range(d)]
        if i < dedicated
        else [Q(0)] * dedicated + [Q(1)]
        for i in range(n)
    ]

    z = [Q(0)] * n
    for j in range(even_shared):
        z[dedicated + j] = Q(1) if j % 2 == 0 else Q(-1)

    x = [zi > 0 for zi in z]
    y = [not xi for xi in x]

    v_x = [gamma if x[c] else -gamma for c in range(dedicated)] + [gamma + eps]
    v_y = [gamma if y[c] else -gamma for c in range(dedicated)] + [gamma]

    direct_x = [dot(u[i], v_x) for i in range(n)]
    direct_y = [dot(u[i], v_y) for i in range(n)]
    corr_x = [Q(0) if x[i] else direct_x[i] + gamma for i in range(n)]
    corr_y = [Q(0) if y[i] else direct_y[i] + gamma for i in range(n)]

    return u, z, x, y, direct_x, direct_y, corr_x, corr_y


class NearCapTest(unittest.TestCase):
    def assertValidWord(self, word, direct, corr, cap, gamma=GAMMA):
        for ans, score_direct, c_i in zip(word, direct, corr):
            self.assertGreaterEqual(c_i, Q(0))
            self.assertLessEqual(c_i, cap)
            margin_score = score_direct - c_i
            if ans:
                self.assertGreaterEqual(margin_score, gamma)
            else:
                self.assertLessEqual(margin_score, -gamma)

    def test_near_cap_witnesses(self):
        for n in range(4, 11):
            for d in range(1, n):
                dedicated = d - 1
                for eps in EPSILONS:
                    cap = 2 * GAMMA + eps
                    u, z, x, y, direct_x, direct_y, corr_x, corr_y = build_instance(
                        n, d, eps
                    )

                    # Kernel condition: sum_i z_i u_i = 0 in Q^d.
                    for c in range(d):
                        self.assertEqual(
                            sum((z[i] * u[i][c] for i in range(n)), Q(0)), Q(0)
                        )
                    self.assertEqual(
                        sum((z[i] * direct_x[i] for i in range(n)), Q(0)), Q(0)
                    )
                    self.assertEqual(
                        sum((z[i] * direct_y[i] for i in range(n)), Q(0)), Q(0)
                    )

                    # Direct-score specification on dedicated and shared coordinates.
                    for i in range(dedicated):
                        self.assertEqual(direct_x[i], GAMMA if x[i] else -GAMMA)
                        self.assertEqual(direct_y[i], GAMMA if y[i] else -GAMMA)
                    for i in range(dedicated, n):
                        self.assertEqual(direct_x[i], GAMMA + eps)
                        self.assertEqual(direct_y[i], GAMMA)

                    # Margins and per-entry caps for both complementary words.
                    self.assertValidWord(x, direct_x, corr_x, cap)
                    self.assertValidWord(y, direct_y, corr_y, cap)

                    support = [i for i in range(n) if z[i] != 0]
                    self.assertGreaterEqual(len(support), n - d)

                    direct_diff_sum = sum(
                        (abs(direct_x[i] - direct_y[i]) for i in support), Q(0)
                    )
                    self.assertLessEqual(
                        direct_diff_sum, (n + len(support)) * eps
                    )

                    oriented_corr_sum = sum(
                        (
                            (corr_y[i] - corr_x[i])
                            if x[i]
                            else (corr_x[i] - corr_y[i])
                            for i in support
                        ),
                        Q(0),
                    )
                    self.assertGreaterEqual(
                        oriented_corr_sum, 2 * len(support) - d * eps
                    )

                    if eps == 0:
                        self.assertEqual(direct_diff_sum, Q(0))
                        self.assertEqual(oriented_corr_sum, 2 * len(support))


if __name__ == "__main__":
    unittest.main()
