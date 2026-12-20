"""Exact Fraction checks for two-context score energy and quadratic stability."""
from fractions import Fraction as Q
from itertools import product
import unittest

GAMMA = Q(1)
DIAG = tuple(Q(k, 2) for k in range(-2, 3))
OFF = tuple(Q(k, 2) for k in range(2, 5))
DELTAS = (Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2))
LAMBDAS = (Q(0), Q(1), Q(2), Q(4))
BASIS = ((Q(1), Q(0)), (Q(0), Q(1)))


def dot(x, y):
    return sum((xi * yi for xi, yi in zip(x, y)), Q(0))


def columns(mat):
    (a, b), (c, d) = mat
    return (a, c), (b, d)


class ContextEnergyTest(unittest.TestCase):
    def test_grid_identity_bound_attainment_and_uniqueness(self):
        rows = []
        for a, d in product(DIAG, repeat=2):
            for b, c in product(OFF, repeat=2):
                mat = ((a, b), (c, d))
                v0, v1 = columns(mat)
                for i in range(2):
                    self.assertEqual((dot(BASIS[i], v0), dot(BASIS[i], v1)), mat[i])
                diff = (v0[0] - v1[0], v0[1] - v1[1])
                norm2, dist2 = dot(v0, v0) + dot(v1, v1), dot(diff, diff)
                self.assertEqual(norm2, a * a + b * b + c * c + d * d)
                self.assertEqual(2 * dist2, ((b - a) + (c - d)) ** 2 + ((b - a) - (c - d)) ** 2)
                rows.append((mat, norm2, dist2))
        self.assertEqual(len(rows), 225)
        for delta, lam in product(DELTAS, LAMBDAS):
            s = max(GAMMA - delta, -lam / 2)
            ideal = ((s, GAMMA), (GAMMA, s))
            opt = 2 * (GAMMA * GAMMA + s * s + lam * (s + GAMMA))
            budget = 2 * delta * delta
            feasible, mins = 0, []
            for mat, norm2, dist2 in rows:
                (a, b), (c, d) = mat
                energy = norm2 + lam * ((a + GAMMA) + (d + GAMMA))
                err = (a - s) ** 2 + (d - s) ** 2 + (b - GAMMA) ** 2 + (c - GAMMA) ** 2
                excess = 2 * ((b - GAMMA) + (c - GAMMA)) + (2 * s + lam) * ((a - s) + (d - s))
                self.assertEqual(energy, opt + err + excess)
                if dist2 > budget:
                    continue
                feasible += 1
                self.assertGreaterEqual(excess, 0)
                self.assertGreaterEqual(energy, opt + err)
                if mat == ideal:
                    self.assertEqual((energy, err), (opt, 0))
                    self.assertEqual(dist2 == budget, s == GAMMA - delta)
                else:
                    self.assertGreater(err, 0)
                    self.assertGreater(energy, opt)
                if energy == opt:
                    mins.append(mat)
            self.assertGreater(feasible, 0)
            self.assertEqual(mins, [ideal])


if __name__ == "__main__":
    unittest.main()
