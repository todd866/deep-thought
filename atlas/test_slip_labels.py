"""Exact rational tests for m-label slip decoding (m = 3..12)."""
from fractions import Fraction as F
from math import floor
from unittest import TestCase

EPS = F(1, 10000)

def radius(m):
    return F(1, 2) - F(1, m)

def label(v, m):
    return floor(m * v / 2) % m

def decode(y, m, j):
    return floor(y + radius(m) - F(2 * j, m)) % 2


class SlipLabelsTest(TestCase):
    def test_bin_edges_within_error_bounds(self):
        for m in range(3, 13):
            r = radius(m)
            env_errs = (-r / 3, F(0), r / 3)
            read_errs = (-(2 * r / 3 - EPS), F(0), 2 * r / 3 - EPS)
            seen, saw_neg = set(), False
            for k in range(-m - 1, m + 2):
                for off in (-EPS / 2, F(0), EPS / 2):
                    for e_env in env_errs:
                        self.assertLessEqual(abs(e_env), r / 3)
                        u = F(2 * k, m) + off - e_env
                        v = u + e_env
                        saw_neg |= v < 0
                        j = label(v, m)
                        seen.add(j)
                        for e_read in read_errs:
                            self.assertLess(abs(e_read), 2 * r / 3)
                            for bit in (0, 1):
                                self.assertEqual(decode(u + bit + e_read, m, j), bit)
            self.assertEqual(seen, set(range(m)))
            self.assertTrue(saw_neg)

    def test_total_error_slightly_above_radius_fails(self):
        for m in range(3, 13):
            r = radius(m)
            cases = (
                (F(0), r / 3, -(2 * r / 3 + EPS)),
                (-EPS / 2, -r / 3, 2 * r / 3 + EPS),
                (F(0), F(0), -(r + EPS)),
                (-EPS / 2, F(0), r + EPS),
            )
            for k in (-m, -1, 0, 1, m):
                for off, e_env, e_read in cases:
                    self.assertEqual(abs(e_read - e_env), r + EPS)
                    u = F(2 * k, m) + off - e_env
                    v = u + e_env
                    j = label(v, m)
                    for bit in (0, 1):
                        self.assertEqual(decode(u + bit + e_read, m, j), 1 - bit)
