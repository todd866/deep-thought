"""Exact Fraction checks for free-tail near-cap direct-score and correction bounds."""
from fractions import Fraction as Q
import unittest

GAMMA, EPS = Q(1), Q(1, 100)
CAP = 2 * GAMMA + EPS
FREE_BITS = 3


def shared_score(suffix):
    return GAMMA + EPS * suffix / ((1 << FREE_BITS) - 1)


def word_scores(u, active, suffix, d):
    ded = d - 1
    v = [GAMMA if active[c] else -GAMMA for c in range(ded)] + [shared_score(suffix)]
    direct = [sum((a * b for a, b in zip(row, v)), Q(0)) for row in u]
    corr = [Q(0) if ans else val + GAMMA for ans, val in zip(active, direct)]
    return direct, corr


class FreeTailTest(unittest.TestCase):
    def assertValidActive(self, active, direct, corr):
        for ans, val, c_i in zip(active, direct, corr):
            self.assertGreaterEqual(c_i, Q(0))
            self.assertLessEqual(c_i, CAP)
            if ans:
                self.assertGreaterEqual(val - c_i, GAMMA)
            else:
                self.assertLessEqual(val - c_i, -GAMMA)

    def test_free_tail_suffix_pairs(self):
        suffixes = range(1 << FREE_BITS)
        scores = [shared_score(s) for s in suffixes]
        self.assertEqual((min(scores), max(scores)), (GAMMA, GAMMA + EPS))
        self.assertEqual(len(set(scores)), 1 << FREE_BITS)
        for m in range(4, 9):
            for d in range(1, m):
                ded = d - 1
                u = [
                    [Q(1 if c == i else 0) for c in range(d)]
                    if i < ded else [Q(0)] * ded + [Q(1)]
                    for i in range(m)
                ]
                x = [False] * ded + [(j % 2 == 0) for j in range(m - ded)]
                y = [not bit for bit in x]
                even = (m - ded) - ((m - ded) % 2)
                z = [Q(0)] * ded + [
                    Q(1 if j % 2 == 0 else -1) if j < even else Q(0)
                    for j in range(m - ded)
                ]
                for c in range(d):
                    self.assertEqual(sum((z[i] * u[i][c] for i in range(m)), Q(0)), Q(0))

                x_runs = [(s, *word_scores(u, x, s, d)) for s in suffixes]
                y_runs = [(s, *word_scores(u, y, s, d)) for s in suffixes]
                for _, dx, cx in x_runs:
                    self.assertValidActive(x, dx, cx)
                    self.assertEqual(sum((z[i] * dx[i] for i in range(m)), Q(0)), Q(0))
                for _, dy, cy in y_runs:
                    self.assertValidActive(y, dy, cy)
                    self.assertEqual(sum((z[i] * dy[i] for i in range(m)), Q(0)), Q(0))

                fixed = range(ded, m - 1)
                self.assertEqual(len(fixed), m - d)
                pairs = set()
                for sx, dx, cx in x_runs:
                    for sy, dy, cy in y_runs:
                        pairs.add((sx, sy))
                        diffs = [dx[i] - dy[i] if x[i] else dy[i] - dx[i] for i in fixed]
                        corrs = [cy[i] - cx[i] if x[i] else cx[i] - cy[i] for i in fixed]
                        for d_i, c_i in zip(diffs, corrs):
                            self.assertGreaterEqual(d_i, -EPS)
                            self.assertGreaterEqual(d_i + c_i, 2 * GAMMA)
                        self.assertLessEqual(sum((d_i + EPS for d_i in diffs), Q(0)), m * EPS)
                        self.assertLessEqual(sum((abs(d_i) for d_i in diffs), Q(0)), (2 * m - d) * EPS)
                        self.assertGreaterEqual(sum(corrs, Q(0)), 2 * (m - d) - d * EPS)
                self.assertEqual(len(pairs), 1 << (2 * FREE_BITS))

    def test_free_tail_900_501_parameters(self):
        n, m, d, k, t = 1000, 900, 501, 43, Q(1, 5)
        self.assertLess(m * EPS, k * (t + EPS))
        self.assertGreaterEqual(m * EPS, (k - 1) * (t + EPS))
        guaranteed = m - d - (k - 1)
        self.assertEqual(guaranteed, 357)
        self.assertLess(m, d + k + guaranteed)
        self.assertEqual(2 * GAMMA - t, Q(9, 5))
        free_bits = n - m
        self.assertEqual((1 << free_bits) * (1 << free_bits), 2 ** 200)


if __name__ == "__main__":
    unittest.main()
