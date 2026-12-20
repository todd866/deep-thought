"""Exact rational tests for 20-label three-reader slip decoding and C_12 bound."""
from fractions import Fraction as F
from itertools import product
from math import floor
from unittest import TestCase

EPS, RAD = F(1, 10000), F(1, 10)
SHIFTS = ((0, 0), (0, 2), (2, 0), (3, 3))
LABELS = tuple((j, u, v) for j in range(5) for u, v in SHIFTS)

def bin_mod(x):
    return floor(5 * x / 2) % 5

def anchors(lbl):
    return (lbl[0], lbl[0] + lbl[1], lbl[0] + lbl[2])

def covers(lbl, cell):
    return all((idx - a) % 5 < 2 for idx, a in zip(cell, anchors(lbl)))

def pick_label(cell):
    return next(lbl for lbl in LABELS if covers(lbl, cell))

def decode(z, anchor):
    return floor(z + RAD - F(2 * anchor, 5)) % 2


class SlipTrioTest(TestCase):
    def test_all_125_cells_covered(self):
        self.assertEqual(len(LABELS), 20)
        cells = tuple(product(range(5), repeat=3))
        self.assertEqual(len(cells), 125)
        self.assertEqual({pick_label(cell) for cell in cells}, set(LABELS))
        for lbl in LABELS:
            self.assertEqual(sum(covers(lbl, cell) for cell in cells), 8)

    def test_decode_all_cells_bits_errors_and_negative_offsets(self):
        cases = (
            ((-2, -1, -1), (F(0), F(0), F(0))),
            ((-1, 0, -2), (F(2, 5) - EPS,) * 3),
            ((0, -1, 1), (F(1, 5),) * 3),
        )
        errs = tuple(product((-RAD + EPS, F(0), RAD - EPS), repeat=3))
        bits = tuple(product((0, 1), repeat=3))
        cells, saw_neg = set(), False
        for qs, offs in cases:
            for cell in product(range(5), repeat=3):
                ms = tuple(5 * q + i for q, i in zip(qs, cell))
                xs = tuple(F(2 * m, 5) + o for m, o in zip(ms, offs))
                self.assertEqual(tuple(floor(5 * x / 2) for x in xs), ms)
                self.assertEqual(tuple(bin_mod(x) for x in xs), cell)
                saw_neg |= all(x < 0 for x in xs)
                cells.add(cell)
                anc = anchors(pick_label(cell))
                for es, bs in product(errs, bits):
                    got = tuple(decode(x + b + e, a) for x, b, e, a in zip(xs, bs, es, anc))
                    self.assertEqual(got, bs)
        self.assertEqual(len(cells), 125)
        self.assertTrue(saw_neg)

    def test_boundaries_and_sharp_radius(self):
        for m in (-6, -5, -1, 0, 1, 5):
            self.assertEqual(floor(5 * (F(2 * m, 5) - EPS) / 2), m - 1)
            self.assertEqual(floor(5 * F(2 * m, 5) / 2), m)
        for q, lbl, b in product((-1, 0), LABELS, (0, 1)):
            for a in anchors(lbl):
                x0 = F(2 * (5 * q + (a % 5)), 5)
                x1 = F(2 * (5 * q + ((a + 1) % 5)), 5) + F(2, 5) - EPS / 2
                self.assertEqual((decode(x0 + b - RAD, a), decode(x0 + b - RAD - EPS, a)), (b, 1 - b))
                self.assertEqual((decode(x1 + b + RAD, a), decode(x1 + b + RAD + EPS, a)), (b, 1 - b))

    def test_cycle12_independent_sets_max_size_five(self):
        indep = [
            s for mask in range(1 << 12)
            for s in (tuple(i for i in range(12) if (mask >> i) & 1),)
            if all((a - b) % 12 not in (5, 6, 7) for a in s for b in s)
        ]
        arcs = {tuple(sorted((k + r) % 12 for r in range(5))) for k in range(12)}
        self.assertEqual((len(indep), max(len(s) for s in indep)), (197, 5))
        self.assertEqual({s for s in indep if len(s) == 5}, arcs)

    def test_group_packing(self):
        def minimum(n, max_group):
            return min(3**a * 8**b * 20**c
                       for c in range(n//3 + 1 if max_group == 3 else 1)
                       for b in range(n//2+1) for a in range(n+1)
                       if a + 2*b + 3*c == n)

        self.assertEqual((minimum(9, 2), minimum(9, 3)), (12288, 8000))
        self.assertEqual((minimum(10, 2), minimum(10, 3)), (32768, 24000))
        bits = lambda n, size: (minimum(n, size)-1).bit_length()
        self.assertEqual(next(n for n in range(1, 11) if bits(n, 3) < bits(n, 2)), 9)
        self.assertEqual((bits(9, 2), bits(9, 3)), (14, 13))
