"""Exact Fraction checks for the pair-tilt lower-bound excess and upper tangent."""
from fractions import Fraction as Q
import unittest

N = 1000
GAMMA = Q(1)
W = Q(1)
DELTA = Q(1, 2)
T = Q(3, 5)
RHO = Q(5, 6)
THRESHOLD = Q(250)


def upper_tangent(x, rho=RHO):
    return (rho * rho + x) / (2 * rho)


def lower_bound_excess(d, n=N, gamma=GAMMA, w=W, delta=DELTA, t=T, rho=RHO):
    x = Q(d, n - 1)
    return (
        (n - d) * t * t
        - n * (t - delta) * (t - delta)
        + (2 * (gamma - t) + w) * n * delta * (1 - upper_tangent(x, rho))
    )


class PairTiltTest(unittest.TestCase):
    def test_first_d_below_250(self):
        first_d = min(d for d in range(1, N) if lower_bound_excess(d) < THRESHOLD)
        self.assertEqual(first_d, 695)

        val_694 = lower_bound_excess(694)
        val_695 = lower_bound_excess(695)
        self.assertEqual(val_694, Q(231273, 925))
        self.assertEqual(val_695, Q(46088, 185))
        self.assertGreater(val_694, THRESHOLD)
        self.assertLess(val_695, THRESHOLD)

        for d in range(1, first_d):
            self.assertGreaterEqual(lower_bound_excess(d), THRESHOLD)
        for d in range(first_d, N):
            self.assertLess(lower_bound_excess(d), THRESHOLD)

    def test_monotonicity_and_affine_form(self):
        step = Q(833, 925)
        values = [lower_bound_excess(d) for d in range(1, N)]

        self.assertEqual(values[0], Q(808542, 925))
        self.assertEqual(values[-1], Q(-616, 25))

        for d, val in enumerate(values, start=1):
            self.assertEqual(val, Q(875) - step * d)

        for prev, nxt in zip(values, values[1:]):
            self.assertGreater(prev, nxt)
            self.assertEqual(prev - nxt, step)

    def test_upper_tangent_by_exact_squares(self):
        self.assertGreater(RHO, 0)
        self.assertEqual(upper_tangent(RHO * RHO), RHO)
        self.assertEqual(upper_tangent(RHO * RHO) ** 2, RHO * RHO)

        gaps = {}
        for d in range(1, N):
            x = Q(d, N - 1)
            u = upper_tangent(x)
            self.assertGreater(u, 0)
            self.assertGreaterEqual(u * u, x)

            diff = u * u - x
            expected_square = ((RHO * RHO - x) / (2 * RHO)) ** 2
            self.assertEqual(diff, expected_square)
            self.assertGreater(diff, 0)
            gaps[d] = diff

        closest_d = min(gaps, key=gaps.get)
        self.assertEqual(closest_d, 694)


if __name__ == "__main__":
    unittest.main()
