"""Exact and discrete-grid checks for the two-row curvature channel."""
from fractions import Fraction
import math
import unittest

from atlas.test_global_fisher import global_fisher_k

F = Fraction


def unit_row(t):
    """Rational row (cos(a)/2, sin(a)/2) from t = tan(a/2)."""
    t = F(t)
    den = 1 + t * t
    return (1 - t * t) / (2 * den), t / den


def gram_pqr(rows):
    p = sum(u * u for u, _ in rows) / 2
    q = sum(v * v for _, v in rows) / 2
    r = sum(u * v for u, v in rows) / 2
    return p, q, r


def exact_det(p, q, r, x, y):
    r2 = x * x + y * y
    return (
        1
        + (1 + p + q) * r2
        + (p * q - r * r) * r2 * r2
        + p * (2 * x * y) ** 2
        - 2 * r * (2 * x * y) * (x * x - y * y)
        + q * (x * x - y * y) ** 2
    )


def float_curvature(a, b, r2=96.0):
    rows = ((math.cos(a) / 2, math.sin(a) / 2), (math.cos(b) / 2, math.sin(b) / 2))
    p, q, r = gram_pqr(rows)
    det_g = exact_det(p, q, r, math.sqrt(r2), 0.0)
    num = 1.0 - p - q - 2.0 * (p * q - r * r) * r2
    return num / (det_g * det_g), num, det_g, (p, q, r)


class CurvatureChannelTest(unittest.TestCase):
    def test_rational_unit_circle_radius_10_boundary(self):
        ts = (
            F(0),
            F(1, 5),
            F(1, 4),
            F(17, 65),
            F(11, 42),
            F(1, 3),
            F(1, 2),
            F(1),
            F(-2, 3),
        )
        neg_seen = pos_seen = False
        for ta in ts:
            ra = unit_row(ta)
            self.assertEqual(4 * (ra[0] ** 2 + ra[1] ** 2), F(1))
            for tb in ts:
                rb = unit_row(tb)
                rows = (ra, rb)
                p, q, r = gram_pqr(rows)
                sin_ab = 4 * (ra[1] * rb[0] - ra[0] * rb[1])
                sin2 = sin_ab * sin_ab
                self.assertEqual(p + q, F(1, 4))
                self.assertEqual(p * q - r * r, sin2 / 64)

                blocks = [(u, v, -u) for u, v in rows]
                for x, y in ((10, 0), (0, 10), (6, 8)):
                    k, d = global_fisher_k(blocks, x, y)
                    self.assertEqual(d, exact_det(p, q, r, F(x), F(y)))
                    self.assertGreater(d, 0)
                    self.assertEqual(k * d * d, (24 - 100 * sin2) / 32)
                    self.assertEqual(k < 0, 100 * sin2 > 24)
                    neg_seen |= k < 0
                    pos_seen |= k > 0
        self.assertTrue(neg_seen and pos_seen)

        # Tight rational bracket around 100 * sin^2(a - b) = 24 at a = 0.
        k_below, _ = global_fisher_k(
            [(u, v, -u) for u, v in (unit_row(0), unit_row(F(17, 65)))], 10, 0
        )
        k_above, _ = global_fisher_k(
            [(u, v, -u) for u, v in (unit_row(0), unit_row(F(11, 42)))], 10, 0
        )
        self.assertGreater(k_below, 0)
        self.assertLess(k_above, 0)

    def test_discrete_angular_grid_and_one_way_subgrid(self):
        for n in (1, 2, 3, 4, 6, 8):
            step = math.pi / (6 * n)
            grid = [i * step for i in range(3 * n + 1)]
            self.assertAlmostEqual(grid[0], 0.0, places=15)
            self.assertAlmostEqual(grid[-1], math.pi / 2, places=15)

            for i, a in enumerate(grid):
                for j, b in enumerate(grid):
                    k, num, det_g, (p, q, r) = float_curvature(a, b, r2=96.0)
                    self.assertGreater(det_g, 0.0)
                    self.assertAlmostEqual(p + q, 0.25, places=15)
                    self.assertAlmostEqual(
                        p * q - r * r, math.sin(a - b) ** 2 / 64.0, places=15
                    )
                    gap = abs(i - j)
                    if gap < n:
                        self.assertGreater(num, 1e-12)
                        self.assertGreater(k, 0.0)
                    elif gap == n:
                        self.assertAlmostEqual(num, 0.0, places=12)
                        self.assertAlmostEqual(k, 0.0, places=14)
                    else:
                        self.assertLess(num, -1e-12)
                        self.assertLess(k, 0.0)

            # One-way distinguishability on Alice 0..n, Bob n..2n.
            rows = []
            for i in range(n + 1):
                row = tuple(
                    float_curvature(grid[i], grid[j], r2=96.0)[1] < -1e-12
                    for j in range(n, 2 * n + 1)
                )
                expected = tuple(j - i > n for j in range(n, 2 * n + 1))
                self.assertEqual(row, expected)
                rows.append(row)

            self.assertEqual(len(set(rows)), n + 1)
            for i1 in range(n + 1):
                for i2 in range(i1 + 1, n + 1):
                    bob_col = i2  # Bob angle index j = n + i2 in n..2n
                    self.assertTrue(rows[i1][bob_col])
                    self.assertFalse(rows[i2][bob_col])


if __name__ == "__main__":
    unittest.main()
