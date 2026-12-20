"""Exact checks for both witnesses and a restricted grid of alternatives."""
from fractions import Fraction as Q
from itertools import combinations, product
import unittest


class SimplexCost(unittest.TestCase):
    def test_geometry(self):
        for n in range(2, 8):
            for delta in map(Q, ("0", "1/2", "1", "2")):
                vectors = []
                total = 0
                # Index n is the all-yes reference.
                for i in range(n + 1):
                    v = [1 - delta * (k == i) for k in range(n)]
                    vectors.append(v)
                    for k, score in enumerate(v):
                        price = (2 - delta) * (k == i)
                        self.assertEqual(score - price, -1 if i == k else 1)
                        total += price
                self.assertEqual(total, n * (2 - delta))
                for i, j in combinations(range(n + 1), 2):
                    squared = sum((x-y)**2 for x, y in zip(vectors[i], vectors[j]))
                    self.assertEqual(squared, (1 if j == n else 2) * delta**2)

    def test_grid(self):
        grid = [Q(i, 2) for i in range(5)]
        for delta in grid:
            best = []
            for drops in product(grid, repeat=3):
                if any(a*a+b*b > 2*delta**2 for a, b in combinations(drops, 2)):
                    continue
                excess = 3*delta - sum(drops)
                self.assertGreaterEqual(excess, 0)
                if not excess:
                    best.append(drops)
            self.assertEqual(best, [(delta,) * 3])

    def test_collapsed(self):
        for n in (2, 3, 7, 1000):
            weight = Q(1, n+1)
            self.assertLessEqual(n * weight**2, 1)
            self.assertEqual(weight * (n+1), 1)
            self.assertEqual(weight * (n+1) - 2, -1)
        self.assertEqual(1000*(2-Q("0.000001")), Q("1999.999"))
