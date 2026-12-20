"""Exact rational tests for shared mod-7 two-coordinate slip labeling."""
from fractions import Fraction as F
from itertools import product
from math import floor
from unittest import TestCase

EPS, RAD = F(1, 10000), F(1, 14)

def bin_mod(v):
    return floor(7 * v / 2) % 7

def pick_k(i, j):
    return next(k for k in range(7) if (i - k) % 7 < 3 and (j - 2 * k) % 7 < 3)

def decode(v, t):
    return floor(v + RAD - F(2 * t, 7)) % 2


class SlipSharedTest(TestCase):
    def test_all_49_cells_covered(self):
        used = set()
        for i, j in product(range(7), repeat=2):
            k = pick_k(i, j)
            self.assertIn(k, range(7))
            self.assertIn((i - k) % 7, (0, 1, 2))
            self.assertIn((j - 2 * k) % 7, (0, 1, 2))
            used.add(k)
        self.assertEqual(used, set(range(7)))

    def test_decode_all_cells_bits_errors_negative_and_boundaries(self):
        offs = (F(0), F(1, 7), F(2, 7) - EPS)
        errs = (-RAD + EPS, F(0), RAD - EPS)
        bits = tuple(product((0, 1), repeat=2))
        cells, saw_neg = set(), False
        for qx, qy in ((-2, -1), (-1, 0), (0, -1), (0, 0)):
            for i, j in product(range(7), repeat=2):
                mx, my = 7 * qx + i, 7 * qy + j
                for ox, oy in product(offs, repeat=2):
                    x, y = F(2 * mx, 7) + ox, F(2 * my, 7) + oy
                    self.assertEqual((floor(7 * x / 2), floor(7 * y / 2)), (mx, my))
                    saw_neg |= mx < 0 and my < 0
                    cells.add((bin_mod(x), bin_mod(y)))
                    k = pick_k(bin_mod(x), bin_mod(y))
                    for ex, ey in product(errs, repeat=2):
                        for bx, by in bits:
                            self.assertEqual(
                                (decode(x + bx + ex, k), decode(y + by + ey, 2 * k)),
                                (bx, by),
                            )
        self.assertEqual(len(cells), 49)
        self.assertTrue(saw_neg)

    def test_boundaries_and_sharp_radius(self):
        for m in (-8, -7, -1, 0, 1, 7):
            self.assertEqual(floor(7 * (F(2 * m, 7) - EPS) / 2), m - 1)
            self.assertEqual(floor(7 * F(2 * m, 7) / 2), m)
        for q, bx, by in product((-1, 0), (0, 1), (0, 1)):
            x0, y0 = F(2 * q), F(2 * q)
            k0 = pick_k(bin_mod(x0), bin_mod(y0))
            self.assertEqual((decode(x0 + bx - RAD - EPS, k0), decode(y0 + by - RAD - EPS, 2 * k0)), (1 - bx, 1 - by))
            x2, y2 = F(2 * q) + F(6, 7) - EPS / 2, F(2 * q) + F(6, 7) - EPS / 2
            k2 = pick_k(bin_mod(x2), bin_mod(y2))
            self.assertEqual((decode(x2 + bx + RAD + EPS, k2), decode(y2 + by + RAD + EPS, 2 * k2)), (1 - bx, 1 - by))
