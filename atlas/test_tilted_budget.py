"""Exact Fraction checks for the tilted-budget objective F(t) = (n - d) t^2 - n (t - delta)^2."""
from fractions import Fraction as Q
import unittest

GAMMA = Q(1)
W = Q(1)
CAP = GAMMA + W / 2
DELTAS = (Q(1, 4), Q(1, 2), Q(1), Q(5, 4))
GRID = tuple(Q(k, 8) for k in range(13))


def tilted_value(n, d, delta, t):
    return (n - d) * t * t - n * (t - delta) * (t - delta)


def tilted_choice(n, d, delta):
    return min(CAP, Q(n) * delta / d)


class TiltedBudgetTest(unittest.TestCase):
    def test_constants_and_grid(self):
        self.assertEqual(CAP, Q(3, 2))
        self.assertEqual(GRID[0], Q(0))
        self.assertEqual(GRID[-1], Q(3, 2))
        self.assertEqual(len(GRID), 13)
        for a, b in zip(GRID, GRID[1:]):
            self.assertEqual(b - a, Q(1, 8))

    def test_tilted_budget_sweep(self):
        cases = 0
        interior = 0
        capped = 0
        for n in range(4, 23):
            for d in range(1, n):
                for delta in DELTAS:
                    cases += 1
                    t_opt = tilted_choice(n, d, delta)
                    f_opt = tilted_value(n, d, delta, t_opt)
                    f_delta = tilted_value(n, d, delta, delta)

                    self.assertGreater(t_opt, delta)
                    self.assertLessEqual(t_opt, CAP)
                    self.assertEqual(f_delta, (n - d) * delta * delta)
                    self.assertGreater(f_opt, f_delta)

                    unconstrained = Q(n) * delta / d
                    if unconstrained < CAP:
                        interior += 1
                        self.assertEqual(t_opt, unconstrained)
                        self.assertEqual(f_opt, Q(n * (n - d), d) * delta * delta)
                    else:
                        capped += 1
                        self.assertEqual(t_opt, CAP)

                    for t in GRID:
                        f_grid = tilted_value(n, d, delta, t)
                        if t == t_opt:
                            self.assertEqual(f_opt, f_grid)
                        else:
                            self.assertGreater(f_opt, f_grid)

        self.assertEqual(cases, 228 * len(DELTAS))
        self.assertGreater(interior, 0)
        self.assertGreater(capped, 0)

    def test_thousand_scale_half_rank(self):
        n, d, delta = 1000, 500, Q(1, 2)
        t_opt = tilted_choice(n, d, delta)
        f_opt = tilted_value(n, d, delta, t_opt)
        f_delta = tilted_value(n, d, delta, delta)

        self.assertEqual(t_opt, Q(1))
        self.assertEqual(f_opt, Q(250))
        self.assertEqual(f_delta, Q(125))
        self.assertGreater(f_opt, f_delta)

        for t in GRID:
            f_grid = tilted_value(n, d, delta, t)
            if t == t_opt:
                self.assertEqual(f_opt, f_grid)
            else:
                self.assertGreater(f_opt, f_grid)


if __name__ == "__main__":
    unittest.main()
