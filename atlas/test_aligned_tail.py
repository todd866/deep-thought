"""Stdlib checks for the 5^-j aligned-tail oscillator series."""
from fractions import Fraction
import math
import random
import unittest

MAX_M = 10


def tail_bound(n):
    return (5.0 ** -n) * 5.0 / 4.0


def peak_time(m):
    return (math.pi / 2.0) * (5 ** m)


def series_sum(coeffs, t, start=0):
    return math.fsum(
        (5.0 ** -j) * c * math.sin(t / (5 ** j))
        for j, c in enumerate(coeffs, start=start)
    )


class AlignedTailTest(unittest.TestCase):
    def test_geometric_uniform_bound(self):
        rng = random.Random(20261220)
        times = [0.0, 0.37, 1.0, math.pi / 3.0, -7.25, 19.5] + [
            peak_time(m) for m in range(MAX_M + 1)
        ] + [rng.uniform(-500.0, 500.0) for _ in range(8)]

        for n in range(MAX_M + 1):
            bound = tail_bound(n)
            self.assertAlmostEqual(
                bound, float(Fraction(5, 4) / (5 ** n)), places=15
            )
            for m in range(n, MAX_M + 1):
                length = m - n + 1
                exact_finite = Fraction(5, 4) * (1 - Fraction(1, 5 ** length)) / (5 ** n)
                self.assertEqual(
                    sum(Fraction(1, 5 ** j) for j in range(n, m + 1)),
                    exact_finite,
                )
                self.assertLess(exact_finite, Fraction(5, 4) / (5 ** n))
                finite_bound = float(exact_finite)
                coeff_cases = [
                    [1.0] * length,
                    [-1.0] * length,
                    [1.0 if i % 2 == 0 else -1.0 for i in range(length)],
                    [rng.uniform(-1.0, 1.0) for _ in range(length)],
                ]
                for coeffs in coeff_cases:
                    for t in times:
                        val = series_sum(coeffs, t, start=n)
                        self.assertLessEqual(abs(val), finite_bound + 1e-15)
                        self.assertLess(abs(val), bound)

    def test_simultaneous_peaks_of_finite_prefixes(self):
        rng = random.Random(20261221)
        for m in range(MAX_M + 1):
            t = peak_time(m)
            for j in range(m + 1):
                self.assertEqual((5 ** (m - j)) % 4, 1)
                self.assertAlmostEqual(math.sin(t / (5 ** j)), 1.0, places=14)

            for n in range(m + 1):
                length = m - n + 1
                exact_peak = float(
                    Fraction(5, 4) * (1 - Fraction(1, 5 ** length)) / (5 ** n)
                )
                self.assertAlmostEqual(
                    series_sum([1.0] * length, t, start=n), exact_peak, places=14
                )
                self.assertAlmostEqual(
                    series_sum([-1.0] * length, t, start=n), -exact_peak, places=14
                )
                self.assertAlmostEqual(
                    tail_bound(n) - exact_peak, tail_bound(m + 1), places=15
                )

                coeffs = [rng.uniform(-1.0, 1.0) for _ in range(length)]
                expected = math.fsum(
                    (5.0 ** -j) * c for j, c in enumerate(coeffs, start=n)
                )
                self.assertAlmostEqual(
                    series_sum(coeffs, t, start=n), expected, places=14
                )

    def test_first_differing_sign_gap(self):
        rng = random.Random(20261222)
        for k in range(MAX_M + 1):
            t = peak_time(k)
            gap_floor = 1.5 * (5.0 ** -k)
            for n in sorted({0, k // 2, k}):
                prefix_len = k - n
                prefix_cases = [
                    [1.0] * prefix_len,
                    [-1.0] * prefix_len,
                    [1.0 if j % 2 == 0 else -1.0 for j in range(prefix_len)],
                    [rng.choice((-1.0, 1.0)) for _ in range(prefix_len)],
                ]
                for m in sorted({k, min(k + 1, MAX_M), MAX_M}):
                    rem_diff_bound = 2.0 * tail_bound(m + 1)
                    tail_len = m - k
                    for prefix in prefix_cases:
                        for sign in (-1.0, 1.0):
                            # Adversarial opposing tail plus a random +/-1 tail and continuous tail.
                            tail_pairs = [
                                ([-sign] * tail_len, [sign] * tail_len),
                                (
                                    [rng.choice((-1.0, 1.0)) for _ in range(tail_len)],
                                    [rng.choice((-1.0, 1.0)) for _ in range(tail_len)],
                                ),
                                (
                                    [rng.uniform(-1.0, 1.0) for _ in range(tail_len)],
                                    [rng.uniform(-1.0, 1.0) for _ in range(tail_len)],
                                ),
                            ]
                            for tail_a, tail_b in tail_pairs:
                                a = prefix + [sign] + tail_a
                                b = prefix + [-sign] + tail_b
                                diff = series_sum(a, t, start=n) - series_sum(b, t, start=n)
                                self.assertGreater(sign * diff, 0.0)
                                self.assertGreaterEqual(abs(diff), gap_floor)
                                # Even after subtracting the worst-case infinite remainder beyond m,
                                # the infinite-series gap stays >= 1.5 * 5^-k.
                                self.assertGreaterEqual(
                                    abs(diff) - rem_diff_bound, gap_floor - 1e-14
                                )
                                if m > k:
                                    self.assertGreater(
                                        abs(diff) - rem_diff_bound, gap_floor
                                    )


if __name__ == "__main__":
    unittest.main()
