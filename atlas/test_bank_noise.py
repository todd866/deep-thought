"""Exact per-lane drift radius and worst-lane collision checks for a d-lane bank."""
from fractions import Fraction
from itertools import product
import unittest


def simulate(d, lane_words, drift):
    xs = [Fraction(0)] * d
    for round_bits in zip(*lane_words):
        for lane, bit in enumerate(round_bits):
            xs[lane] = (xs[lane] + 2 * bit) / 3
            for j in range(d):
                xs[j] += drift[j] if isinstance(drift, list) else drift
    return xs


class BankNoiseTest(unittest.TestCase):
    def test_per_lane_endpoint_radius(self):
        e = Fraction(1, 7)
        for d in range(1, 7):
            for n in range(1, 7):
                geo = sum(Fraction(1, 3**j) for j in range(n))
                zero_word = (0,) * n
                for i in range(d):
                    radius = (d - Fraction(2 * i, 3)) * e * geo
                    for word in product((0, 1), repeat=n):
                        words = [word if j == i else zero_word for j in range(d)]
                        mid = simulate(d, words, Fraction(0))[i]
                        pos = simulate(d, words, e)[i]
                        neg = simulate(d, words, -e)[i]
                        self.assertEqual((pos - neg) / 2, radius)
                        self.assertEqual(pos - mid, radius)
                        self.assertEqual(mid - neg, radius)

    def test_worst_lane_collision(self):
        for d in range(1, 7):
            for n in range(1, 7):
                for k in range(1, n + 1):
                    u = [1] * (n - k) + [0] * k
                    v = [0] * (n - k) + [1] + [0] * (k - 1)
                    e = Fraction(3 ** (n - k) + 1, 3 * d * (3**n - 1))
                    sub = e - Fraction(1, 3 * d * 3**n)
                    left = simulate(d, [u] * d, e)
                    right = simulate(d, [v] * d, -e)
                    mid_u = simulate(d, [u] * d, Fraction(0))[0]
                    mid_v = simulate(d, [v] * d, Fraction(0))[0]
                    self.assertEqual(left[0], right[0])
                    idle = [[0] * n] * (d-1)
                    self.assertEqual(simulate(d, [u] + idle, [e] + [0]*(d-1)),
                                     simulate(d, [v] + idle, [-e] + [0]*(d-1)))
                    self.assertEqual(left[0], (mid_u + mid_v) / 2)
                    self.assertLess(simulate(d, [u] * d, sub)[0], simulate(d, [v] * d, -sub)[0])
                    for i in range(1, d):
                        self.assertLess(left[i], right[i])


if __name__ == "__main__":
    unittest.main()
