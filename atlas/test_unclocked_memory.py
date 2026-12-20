"""Exact Fraction checks for unclocked three-bit memory under logistic gain."""
from fractions import Fraction
from itertools import product
import unittest

EPS = Fraction(1, 100)
SUFFIXES = tuple(product((0, 1), repeat=3))
RS = [Fraction(2**t, 99 + 2**t) for t in range(37)]
ONES = [Fraction(0)]
for _r in RS:
    ONES.append((ONES[-1] + 2 * _r) / 3)


def run(word, err=Fraction(0)):
    x = Fraction(0)
    for r, bit in zip(RS, word):
        x = (x + 2 * r * bit) / 3 + err
    return x


def interval(n, suf):
    lo, hi = Fraction(0), ONES[n - 3]
    for t, bit in zip(range(n - 3, n), suf):
        lo, hi = (lo + 2 * RS[t] * bit) / 3, (hi + 2 * RS[t] * bit) / 3
    rad = Fraction(3, 200) * (1 - Fraction(1, 3**n))
    return lo - rad, hi + rad


class UnclockedMemoryTest(unittest.TestCase):
    def test_age_free_decoder(self):
        for n in range(16, 37):
            for c, b, a in SUFFIXES:
                for z in interval(n, (c, b, a)):
                    self.assertEqual((27*z + Fraction(11, 20)) // 2, 9*a + 3*b + c)

    def test_gain_recurrence(self):
        self.assertEqual(RS[0], EPS)
        for t in range(36):
            self.assertTrue(0 < RS[t] < 1 and RS[t + 1] == 2 * RS[t] / (1 + RS[t]))

    def test_suffix_intervals_and_extremes(self):
        for n in range(3, 8):
            rad = Fraction(3, 200) * (1 - Fraction(1, 3**n))
            for s in SUFFIXES:
                vals = [run(p + s) for p in product((0, 1), repeat=n - 3)]
                self.assertEqual(interval(n, s), (min(vals) - rad, max(vals) + rad))
        for n in (3, 11, 15, 20, 36):
            for s in SUFFIXES:
                self.assertEqual(interval(n, s), (run((0,) * (n - 3) + s, -EPS), run((1,) * (n - 3) + s, EPS)))

    def test_known_and_unclocked_windows(self):
        iv10 = sorted(interval(10, s) for s in SUFFIXES)
        self.assertTrue(any(a[1] >= b[0] for a, b in zip(iv10, iv10[1:])))
        for n in range(11, 37):
            iv = sorted(interval(n, s) for s in SUFFIXES)
            self.assertTrue(all(a[1] < b[0] for a, b in zip(iv, iv[1:])), f"overlap at n={n}")
        (lo15, hi15), (lo20, hi20) = interval(15, (1, 1, 1)), interval(20, (0, 1, 1))
        self.assertTrue(lo20 < lo15 < hi20 < hi15)
        env = sorted(
            (min(interval(n, s)[0] for n in range(16, 37)), max(interval(n, s)[1] for n in range(16, 37)))
            for s in SUFFIXES
        )
        self.assertTrue(all(a[1] < b[0] for a, b in zip(env, env[1:])))


if __name__ == "__main__":
    unittest.main()
