"""Exact Fraction checks for paired coordinates under shared and residual noise."""
from fractions import Fraction
from itertools import product
import unittest


def run_scalar(word, rs):
    z = Fraction(0)
    for b, r in zip(word, rs):
        z = z / 3 + Fraction(2 * b, 3) + r
    return z


def run_pair(word, sign, gs, aa, cc):
    x = y = Fraction(0)
    for b, g, a, c in zip(word, gs, aa, cc):
        x = x / 3 + Fraction(2 * b, 3) + g + a
        y = y / 3 + Fraction(sign * 2 * b, 3) + g + c
    return x, y


class PairedNoiseTest(unittest.TestCase):
    def test_each_marginal_can_hide_every_word(self):
        for n in range(1, 10):
            center = (1 - Fraction(1, 3**n)) / 2
            z = [Fraction(0)] * n
            for w in product((0, 1), repeat=n):
                g = [Fraction(1 - 2*b, 3) for b in w]
                self.assertEqual(run_pair(w, 1, g, z, z), (center, center))
                self.assertEqual(run_pair(w, -1, g, z, z)[0], center)
                self.assertEqual(run_pair(w, -1, [-a for a in g], z, z)[1], -center)

    def test_paired_noise_reduction_and_collisions(self):
        for n in range(1, 7):
            z = [Fraction(0)] * n
            gs = [Fraction((-1) ** i * (2 * i + 3), 5 + i) for i in range(n)]
            aa = [Fraction(i - 2, 7 + 2 * i) for i in range(n)]
            cc = [Fraction(3 - 2 * i, 11 + i) for i in range(n)]
            diff_r = [(a - c) / 2 for a, c in zip(aa, cc)]
            xr = [g + a for g, a in zip(gs, aa)]
            yr = [g + c for g, c in zip(gs, cc)]
            for w in product((0, 1), repeat=n):
                x, y = run_pair(w, -1, gs, aa, cc)
                self.assertEqual((x - y) / 2, run_scalar(w, diff_r))
                self.assertEqual(run_pair(w, 1, gs, aa, cc), (run_scalar(w, xr), run_scalar(w, yr)))

            p3, m3, zeros, ones = [Fraction(1, 3)] * n, [Fraction(-1, 3)] * n, (0,) * n, (1,) * n
            same = run_pair(zeros, 1, p3, z, z)
            self.assertEqual(same, run_pair(ones, 1, m3, z, z))
            self.assertEqual(same, ((1 - Fraction(1, 3**n)) / 2,) * 2)
            ox0, oy0 = run_pair(zeros, -1, p3, z, z)
            ox1, oy1 = run_pair(ones, -1, m3, z, z)
            self.assertEqual(((ox0 - oy0) / 2, (ox1 - oy1) / 2), (0, 1 - Fraction(1, 3**n)))

            e = Fraction(2, 3 * (3**n - 1))
            sub = e - Fraction(1, 3 ** (n + 1))
            for tail in product((0, 1), repeat=n - 1):
                u, v = (0,) + tail, (1,) + tail
                pu, pv = run_pair(u, -1, gs, [e] * n, [-e] * n), run_pair(v, -1, gs, [-e] * n, [e] * n)
                self.assertEqual(pu, pv)
                self.assertEqual((pu[0] - pu[1]) / 2, (run_scalar(u, z) + run_scalar(v, z)) / 2)
                su, sv = run_pair(u, -1, gs, [sub] * n, [-sub] * n), run_pair(v, -1, gs, [-sub] * n, [sub] * n)
                self.assertLess((su[0] - su[1]) / 2, (sv[0] - sv[1]) / 2)


if __name__ == "__main__":
    unittest.main()
