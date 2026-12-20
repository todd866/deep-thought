"""Exact Fraction sweep of rank-d constructions for n=2..10 and d=1..n-1."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

GAMMA = Q(1)
DELTAS = (Q(1, 10), Q(1), Q(2))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def build_witness(n, d, delta):
    m = n - d + 1
    u = [[Q(c == k) for c in range(d)] if k < d - 1 else [Q(0)] * (d - 1) + [Q(1, m)]
         for k in range(n)]
    base = [GAMMA] * (d - 1) + [GAMMA * m]
    v = [[base[c] - (delta if c == i < d - 1 else Q(0)) for c in range(d)]
         for i in range(n)]
    return m, u, base, v


class RankSweepTest(unittest.TestCase):
    def test_rank_sweep(self):
        cases = 0
        for n in range(2, 11):
            for d in range(1, n):
                for delta in DELTAS:
                    cases += 1
                    m, u, base, v = build_witness(n, d, delta)
                    cols = [[u[k][c] for k in range(n)] for c in range(d)]
                    for c, col in enumerate(cols):
                        norm2 = dot(col, col)
                        self.assertEqual(norm2, Q(1) if c < d - 1 else Q(1, m))
                        self.assertLessEqual(norm2, 1)
                    for a, b in combinations(range(d), 2):
                        self.assertEqual(dot(cols[a], cols[b]), 0)
                    for i, j in combinations(range(n), 2):
                        dist2 = sum((x - y) ** 2 for x, y in zip(v[i], v[j]))
                        self.assertEqual(dist2, ((i < d - 1) + (j < d - 1)) * delta**2)
                        self.assertLessEqual(dist2, 2 * delta**2)
                    for k in range(n):
                        self.assertEqual(dot(u[k], base), GAMMA)
                    total = Q(0)
                    for i in range(n):
                        for k in range(n):
                            score = dot(u[k], v[i])
                            corr = score + GAMMA if k == i else Q(0)
                            self.assertGreaterEqual(corr, 0)
                            self.assertEqual(score - corr, -GAMMA if k == i else GAMMA)
                            total += corr
                    savings = 2 * GAMMA * n - total
                    self.assertEqual(savings, (d - 1) * delta)
                    self.assertGreater(d, (n - 1) * (savings / (n * delta)) ** 2)
        self.assertEqual(cases, 45 * len(DELTAS))


if __name__ == "__main__":
    unittest.main()
