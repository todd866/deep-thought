"""Exact Fraction checks for rank-d context-energy gap on n=4..12, d=1..n."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

GAMMA, DELTA = Q(1), Q(2)
WS = (Q(0), Q(1), Q(2))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def norm2(x, g):
    return sum((c * t * t for c, t in zip(g, x)), Q(0))


def build_witness(n, d, s):
    if d == n:
        return ([1] * n,
                [[Q(c == j) for c in range(n)] for j in range(n)],
                [[s if c == i else GAMMA for c in range(n)] for i in range(n)])
    k = n - d + 1
    u = [[Q(c == j) for c in range(d)] if j < d - 1 else [Q(0)] * (d - 1) + [Q(1)] for j in range(n)]
    v = [[s if c == i else GAMMA for c in range(d - 1)] + [GAMMA] for i in range(n)]
    return [1] * (d - 1) + [k], u, v


class RankGapTest(unittest.TestCase):
    def test_rank_gap_sweep(self):
        cases = 0
        for n in range(4, 13):
            for w in WS:
                s = max(GAMMA - DELTA, -w / 2)
                self.assertEqual(s, -w / 2)
                ideal = n * ((n - 1) * GAMMA**2 + s**2 + w * (GAMMA + s))
                for d in range(1, n + 1):
                    cases += 1
                    g, u, v = build_witness(n, d, s)
                    cols = [[u[j][c] for j in range(n)] for c in range(d)]
                    for c, col in enumerate(cols):
                        self.assertEqual(dot(col, col) / g[c], Q(1))
                    for a, b in combinations(range(d), 2):
                        self.assertEqual(dot(cols[a], cols[b]), Q(0))
                    for i, j in combinations(range(n), 2):
                        diff = [x - y for x, y in zip(v[i], v[j])]
                        self.assertLessEqual(norm2(diff, g), 2 * DELTA**2)
                    scores = [[dot(u[j], v[i]) for j in range(n)] for i in range(n)]
                    for i in range(n):
                        self.assertEqual(dot(u[i], [GAMMA] * d), GAMMA)
                        self.assertEqual(norm2(v[i], g), dot(scores[i], scores[i]))
                        for j in range(n):
                            want = GAMMA if i != j else (s if d == n or i < d - 1 else GAMMA)
                            self.assertEqual(scores[i][j], want)
                        self.assertGreaterEqual(scores[i][i] + GAMMA, Q(0))
                    ctx_norm2 = sum((norm2(vi, g) for vi in v), Q(0))
                    no_sum = sum((scores[i][i] for i in range(n)), Q(0))
                    excess = ctx_norm2 + w * (no_sum + n) - ideal
                    expected = Q(0) if d == n else (n - d + 1) * (1 - s) ** 2
                    self.assertEqual(excess, expected)
                    self.assertGreaterEqual(excess, (n - d) * (1 - s) ** 2)
        self.assertEqual(cases, 72 * len(WS))


if __name__ == "__main__":
    unittest.main()
