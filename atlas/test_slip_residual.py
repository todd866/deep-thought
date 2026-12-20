"""Tag-4 parity residual test for unknown initial trit vectors."""
from fractions import Fraction
from itertools import product
from math import comb
from unittest import TestCase

from atlas.test_slip_order import CELLS, emit


def match_prob(h):
    return (1 + Fraction(21, 25) ** h) / 2


def opt_accuracy(p, t):
    return sum(
        comb(t, k) * max(Fraction(k == 0), p ** (t - k) * (1 - p) ** k)
        for k in range(t + 1)
    ) / 2


class SlipResidualTest(TestCase):
    def test_single_site_mismatch_is_trit_agnostic(self):
        for s in range(3):
            diff = {c for c in CELLS if (emit(s, c) == 4) != (emit(0, c) == 4)}
            self.assertEqual(diff, set() if s == 0 else {(4, 2), (4, 3)})

    def test_parity_residual_exhaustive_n1_to_n3(self):
        tag4 = tuple(tuple(emit(s, c) == 4 for c in CELLS) for s in range(3))
        m = len(CELLS)
        for n in (1, 2, 3):
            zero_par = [sum(tag4[0][i] for i in idx) & 1 for idx in product(range(m), repeat=n)]
            for s in product(range(3), repeat=n):
                matches = sum(
                    (sum(tag4[t][i] for t, i in zip(s, idx)) & 1) == zp
                    for idx, zp in zip(product(range(m), repeat=n), zero_par)
                )
                h = sum(t != 0 for t in s)
                self.assertEqual(Fraction(matches, m ** n), match_prob(h))

    def test_worst_case_nine_trials_threshold(self):
        self.assertEqual((match_prob(0), match_prob(1)), (1, Fraction(23, 25)))
        for h in range(1, 10):
            self.assertGreater(match_prob(h), match_prob(h + 1))
        for t in range(13):
            worst = 1 - match_prob(1) ** t / 2
            for h in range(1, 6):
                p = match_prob(h)
                acc = 1 - p ** t / 2
                self.assertEqual(opt_accuracy(p, t), acc)
                self.assertGreaterEqual(acc, worst)
        for t in range(20):
            worst = 1 - match_prob(1) ** t / 2
            self.assertEqual(worst >= Fraction(3, 4), t >= 9)

    def test_only_two_binary_cube_colorings(self):
        for n in (1, 2, 3):
            vertices = range(2**n)
            good = {c for c in product((0, 1), repeat=len(vertices))
                    if all(c[v] != c[v ^ (1 << i)] for v in vertices for i in range(n))}
            self.assertEqual(good, {tuple((v.bit_count()+k)%2 for v in vertices) for k in (0,1)})
