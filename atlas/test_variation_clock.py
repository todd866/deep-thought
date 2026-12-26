from fractions import Fraction as F
from itertools import accumulate, product
import unittest

tv = lambda x: sum(abs(v) for v in x)
cost = lambda x, w: sum(v * v / wi for v, wi in zip(x, w))
w_opt = lambda x: tuple(abs(v) / tv(x) for v in x)
weights = lambda n, d=6: [tuple(F(k, d) for k in c) for c in product(range(1, d), repeat=n) if sum(c) == d]
paths = lambda n: list(product((F(-1), F(-1, 2), F(1, 2), F(1)), repeat=n))

class TimeFreePathAuditTest(unittest.TestCase):
    def test_arbitrary_subsets(self):
        for x in paths(3):
            for w in weights(3):
                for mask in product((0, 1), repeat=3):
                    error = sum(t * (abs(v) - tv(x)*u) for t, v, u in zip(mask, x, w))
                    self.assertLessEqual(4*error**2, cost(x, w)-tv(x)**2)

    def test_exact_one_percent(self):
        # A closed walk with 55% of its length in the first 50% of its budget.
        x = (F(50), F(-5), F(-45))
        w = (F(5, 11), F(1, 22), F(1, 2))
        self.assertEqual((sum(x), sum(w)), (0, 1))
        self.assertEqual(cost(x, w)/tv(x)**2, F(101, 100))
        self.assertEqual(tv(x[:2])/tv(x)-sum(w[:2]), F(1, 20))

    def test_excess_and_optimum(self):
        for n in (2, 3):
            ws = weights(n)
            for x in paths(n):
                L, wo = tv(x), w_opt(x)
                self.assertEqual((all(u > 0 for u in wo), sum(wo), cost(x, wo)), (True, 1, L * L))
                for w in ws + [wo]:
                    ex = sum((abs(v) - L * wi) ** 2 / wi for v, wi in zip(x, w))
                    self.assertEqual(cost(x, w) - L * L, ex)
                    self.assertTrue(ex == 0 if w == wo else ex > 0)

    def test_proportional_splitting_invariance(self):
        for x in paths(2):
            wo = w_opt(x)
            for w in weights(2) + [wo]:
                for i, p in product((0, 1), (F(1, 4), F(1, 3), F(1, 2))):
                    xs = x[:i] + (p * x[i], (1 - p) * x[i]) + x[i + 1:]
                    ws = w[:i] + (p * w[i], (1 - p) * w[i]) + w[i + 1:]
                    self.assertEqual((sum(ws), tv(xs), cost(xs, ws)), (1, tv(x), cost(x, w)))
                    if w == wo:
                        self.assertEqual(w_opt(xs), ws)

    def test_backtracking_and_intermediate_variation(self):
        for x in paths(2) + paths(3):
            L, mono = tv(x), len({v > 0 for v in x}) == 1
            self.assertTrue(L * L == sum(x) ** 2 if mono else L * L > sum(x) ** 2)
        ex = ((F(1), F(1)), (F(1), F(2), F(-1)), (F(2), F(-1), F(1)))
        self.assertEqual([sum(p) for p in ex], [2, 2, 2])
        at1 = [[v / tv(p) for s, v in zip(accumulate(p[:-1]), accumulate(map(abs, p[:-1]))) if s == 1] for p in ex]
        self.assertEqual(at1, [[F(1, 2)], [F(1, 4)], [F(3, 4)]])

if __name__ == "__main__":
    unittest.main()
