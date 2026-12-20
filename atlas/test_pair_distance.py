"""Exact Fraction checks for Euclidean pair distance and interaction cost."""
from fractions import Fraction
from itertools import product
import unittest

GAMMA = Fraction(1)
DELTAS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def pair_state(x, y, delta, n=3):
    v = [GAMMA if (x >> i) & 1 else (GAMMA - delta if (y >> i) & 1 else -GAMMA) for i in range(n)]
    h2 = [2 * GAMMA - delta if not ((x >> i) & 1) and ((y >> i) & 1) else Fraction(0) for i in range(n)]
    return v, h2


class PairDistanceTest(unittest.TestCase):
    def test_all_ordered_pairs_n3(self):
        n = 3
        u = [[Fraction(i == j) for j in range(n)] for i in range(n)]
        for i, j in product(range(n), repeat=2):
            self.assertEqual(dot(u[i], u[j]), Fraction(i == j))
        for delta in DELTAS:
            pairs = 0
            for x, y in product(range(1 << n), repeat=2):
                pairs += 1
                vx, hx = pair_state(x, y, delta, n)
                vy, hy = pair_state(y, x, delta, n)
                for word, v, h2 in ((x, vx, hx), (y, vy, hy)):
                    for i in range(n):
                        self.assertGreaterEqual(h2[i], 0)
                        self.assertEqual(dot(u[i], v) - h2[i], GAMMA if (word >> i) & 1 else -GAMMA)
                k = (x ^ y).bit_count()
                diff = [a - b for a, b in zip(vx, vy)]
                self.assertEqual(dot(diff, diff), k * delta * delta)
                self.assertEqual(sum(hx, Fraction(0)) + sum(hy, Fraction(0)), k * (2 * GAMMA - delta))
            self.assertEqual(pairs, 64)

    def test_unequal_gap_allocations_cannot_improve_cost(self):
        for k in (1, 2, 3):
            q = 10 if k == 2 else 6
            for delta in DELTAS:
                budget, base = k * delta * delta, k * (2 * GAMMA - delta)
                vals, m = [], 0
                while (g := Fraction(m, q)) * g <= budget:
                    h2 = max(Fraction(0), 2 * GAMMA - g)
                    self.assertLessEqual((GAMMA - g) - h2, -GAMMA)
                    vals.append((g, g * g, h2))
                    m += 1
                saw_opt, exact_unequal = False, 0
                for combo in product(vals, repeat=k):
                    sq = sum((item[1] for item in combo), Fraction(0))
                    if sq > budget:
                        continue
                    gaps = tuple(item[0] for item in combo)
                    cost = sum((item[2] for item in combo), Fraction(0))
                    error = sum((g - delta) ** 2 for g in gaps)
                    self.assertLessEqual(error, 2 * delta * (cost - base))
                    if gaps == (delta,) * k:
                        self.assertEqual((sq, cost), (budget, base))
                        saw_opt = True
                    else:
                        self.assertGreater(cost, base)
                        exact_unequal += len(set(gaps)) > 1 and sq == budget
                self.assertTrue(saw_opt)
                if k >= 2 and delta > 0:
                    self.assertGreater(exact_unequal, 0)


if __name__ == "__main__":
    unittest.main()
