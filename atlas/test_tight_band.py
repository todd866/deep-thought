"""Exact Fraction checks for tight-band rates, times, and rate-shift fragility."""
from fractions import Fraction
import unittest

NS = (2, 8, 32, 1024)
LS = (1, 100)


def rate(L, i):
    return Fraction(2 * L) + Fraction(1, 2 * 8 ** i)


def time(L, n, j):
    return 4 * L * 8 ** n + 8 ** j


def sample_indices(n):
    if n <= 8:
        return tuple(range(n))
    return tuple(sorted({0, 1, 2, n // 2 - 1, n // 2, n // 2 + 1, n - 2, n - 1}))


class TightBandTest(unittest.TestCase):
    def test_selected_samples_match_original_mod_two(self):
        for n in NS:
            idxs = sample_indices(n)
            for L in LS:
                for i in idxs:
                    r_i = rate(L, i)
                    for j in idxs:
                        angle = r_i * time(L, n, j)
                        orig = Fraction(8 ** j, 2 * 8 ** i)
                        diff = angle - orig
                        self.assertEqual((diff.denominator, diff.numerator % 2), (1, 0))
                        self.assertEqual(angle % 2, orig % 2)
                        expected = (Fraction(1, 2) if i == j else
                                    (0 if i < j else Fraction(1, 2 * 8 ** (i - j))))
                        self.assertEqual(angle % 2, expected)

    def test_narrow_relative_bands(self):
        for n in NS:
            idxs = sample_indices(n)
            for L in LS:
                rates = [rate(L, i) for i in idxs]
                times = [time(L, n, j) for j in idxs]
                self.assertTrue(all(a > b for a, b in zip(rates, rates[1:])))
                self.assertTrue(all(a < b for a, b in zip(times, times[1:])))
                r_max, r_min = rates[0], rates[-1]
                t_min, t_max = times[0], times[-1]
                self.assertTrue(2 * L < r_min < r_max == Fraction(2 * L) + Fraction(1, 2))
                self.assertLess((r_max - r_min) / r_min, Fraction(1, 4 * L))
                self.assertTrue(4 * L * 8 ** n < t_min < t_max == 4 * L * 8 ** n + 8 ** (n - 1))
                self.assertLess(Fraction(t_max - t_min, t_min), Fraction(1, 32 * L))

    def test_rate_shift_hits_half_integers(self):
        for n in NS:
            j = n - 1
            for L in LS:
                t_j = time(L, n, j)
                shift = Fraction(1, 2 * t_j)
                self.assertLess(shift, Fraction(1, 8 * L * 8 ** n))
                for i in range(n):
                    before = rate(L, i) * t_j
                    self.assertEqual(before % 2, 0 if i < j else Fraction(1, 2))
                    after = before + (shift * t_j if i < j else 0)
                    self.assertEqual(after % 2, Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
