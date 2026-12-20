"""Mean squared edge difference at unit phase spread on rings and cliques."""
from fractions import Fraction as F
from itertools import combinations
from unittest import TestCase


def ring_phase(n):
    a, b = n // 2, (n + 1) // 2
    p = [F(0)] * n
    for i in range(1, a + 1):
        p[i] = F(i, a)
    for k in range(1, b):
        p[(n - k) % n] = F(k, b)
    p[a] = F(1)
    return p


def ring_edge_mse(n):
    p = ring_phase(n)
    return sum((p[(i + 1) % n] - p[i]) ** 2 for i in range(n)) / n


def clique_edge_mse(n, s, t):
    p = [F(1, 2)] * n
    p[s], p[t] = F(0), F(1)
    m = n * (n - 1) // 2
    return sum((p[i] - p[j]) ** 2 for i, j in combinations(range(n), 2)) / m


def weighted_midpoint_average(n, w):
    def mse(s, t):
        p = [F(1, 2)] * n
        p[s], p[t] = F(0), F(1)
        return sum(w[i][j] * (p[i] - p[j]) ** 2 for i in range(n) for j in range(i + 1, n))
    m = n * (n - 1) // 2
    return sum(mse(s, t) for s, t in combinations(range(n), 2)) / m


class ContinuousRing(TestCase):
    def test_spread_one(self):
        for n in range(3, 15):
            a, b = n // 2, (n + 1) // 2
            ring = ring_edge_mse(n)
            clique = clique_edge_mse(n, 0, n - 1)
            self.assertEqual(ring, F(1, a * b))
            self.assertEqual(clique, F(1, n - 1))
            self.assertLessEqual(ring, clique)

    def test_weighted_graph(self):
        for n in range(3, 15):
            raw = {(i, j): F(i * j + 1, n ** 3) for i in range(n) for j in range(i + 1, n)}
            scale = sum(raw.values())
            w = [[raw[(i, j)] / scale if j > i else F(0) for j in range(n)] for i in range(n)]
            self.assertEqual(weighted_midpoint_average(n, w), F(1, n - 1))
            alt = {(i, j): F(1, n * (n - 1) // 2) for i in range(n) for j in range(i + 1, n)}
            uniform = [[alt[(i, j)] if j > i else F(0) for j in range(n)] for i in range(n)]
            self.assertEqual(weighted_midpoint_average(n, uniform), F(1, n - 1))
    def test_star_crossover(self):
        for n in range(3, 31):
            p = [F(1, 2)] * n
            p[1], p[2] = F(0), F(1)
            star = sum((phase-p[0])**2 for phase in p[1:]) / (n-1)
            self.assertEqual(star, F(1, 2*(n-1)))
            self.assertEqual(star > ring_edge_mse(n), n >= 8)
