"""Independent grid and formula checks for the two-voice example in ORBIT.md."""
import math
import unittest


class CalibrationTests(unittest.TestCase):
    def test_exact_correction_on_refined_grids(self):
        # Each coordinate has n ticks per turn, a ticks per 15 degrees.
        # V is twice the correction in ticks *before* multiplication by 12.
        for a in (1, 2, 3, 4, 5, 6):
            n = 24 * a

            def d(x, y):
                return min((x - y) % n, (y - x) % n)

            def v(x, y):
                return max(-2 * min(d(x, 0), d(y, 0)),
                           min(0, d(x, y) - 2 * a),
                           2 * (a - max(d(x, a), d(y, -a))))

            grid = [[v(x, y) for y in range(n)] for x in range(n)]
            for x in range(n):
                self.assertEqual(grid[x][0], 0)
                self.assertEqual(grid[0][x], 0)
                step = grid[(x + a) % n][x - a] - grid[x][x]
                self.assertEqual(step, 2 * a)
                self.assertEqual(12 * a + 6 * step, n)  # one full turn
            # Horizontal, vertical and both diagonal edges generate the max metric.
            slope = max(abs(grid[x][y] - grid[(x + i) % n][(y + j) % n])
                        for x in range(n) for y in range(n)
                        for i, j in ((0, 1), (1, 0), (1, 1), (1, -1)))
            self.assertEqual(6 * slope, 12)

    def test_smooth_correction(self):
        a = math.pi / 12

        def denominator(x):
            return (1 - math.cos(x)) ** 2 + (math.cos(x) - math.cos(a)) ** 2

        def correction(x, y):
            g = (1 - math.cos(x)) * (1 - math.cos(y))
            w = (1 - math.cos(x - y)) / (1 - math.cos(2 * a))
            return math.pi * g * (w / denominator(x - a) - (1 - w) / denominator(x))

        for i in range(1440):
            x = 2 * math.pi * i / 1440
            self.assertEqual(correction(0, x), 0)
            self.assertEqual(correction(x, 0), 0)
            delta = correction(x + a, x - a) - correction(x, x)
            self.assertAlmostEqual(delta, math.pi, delta=1e-9)


if __name__ == "__main__":
    unittest.main()
