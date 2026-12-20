"""Counting bounds for covering (Fin 5)^n by two-bin cyclic boxes."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase


def bits(m):
    return (m - 1).bit_length()


def upper_bound(n):
    return 3 * n * ((5**n + 2**n - 1) // 2**n)


class SlipRateTest(TestCase):
    def test_counting_bounds_and_bernoulli_union_n1_to_150(self):
        low = 1
        for n in range(1, 151):
            tot, box = 5**n, 2**n
            prev, low = low, (5 * low + 1) // 2
            q, M = (tot + box - 1) // box, upper_bound(n)
            self.assertTrue((q - 1) * box < tot <= q * box)
            self.assertGreaterEqual(2 * low, 5 * prev)
            self.assertTrue(q <= low <= M)
            self.assertTrue(bits(q) <= bits(low) <= bits(M) <= bits(q) + (3 * n).bit_length())
            p = F(box, tot)
            self.assertLess((1 - p) * (1 + p), 1)
            self.assertGreaterEqual(1 + q * p, 2)
            self.assertLess(tot * F(1, 2) ** (3 * n), 1)
            if n <= 4:
                self.assertGreaterEqual((1 + p) ** q, 1 + q * p)
                self.assertLess((1 - p) ** q, F(1, 2))
                self.assertLess(tot * (1 - p) ** M, 1)

    def test_packed_trios_vs_general_upper_bits(self):
        for n in range(3, 151, 3):
            M, trio = upper_bound(n), 20 ** (n // 3)
            self.assertEqual(M < trio, n >= 66)
            self.assertEqual(bits(M) < bits(trio), n >= 66)
        self.assertEqual((bits(upper_bound(63)), bits(20**21)), (91, 91))
        self.assertEqual((bits(upper_bound(66)), bits(20**22)), (95, 96))
        self.assertEqual((bits(upper_bound(150)), bits(20**50)), (208, 217))

    def test_small_enumerated_anchor_incidence(self):
        low = 1
        for n in (1, 2, 3):
            low = (5 * low + 1) // 2
            pts = tuple(product(range(5), repeat=n))
            boxes = [frozenset(x for x in pts if all((xi - ai) % 5 < 2 for ai, xi in zip(a, x))) for a in pts]
            self.assertEqual(len(pts), 5**n)
            self.assertEqual({len(b) for b in boxes}, {2**n})
            deg = {x: sum(x in b for b in boxes) for x in pts}
            self.assertEqual(set(deg.values()), {2**n})
            self.assertEqual(sum(deg.values()), 10**n)
            unc, picks = set(pts), 0
            while unc:
                best = max(boxes, key=lambda b: len(b & unc))
                self.assertGreaterEqual(len(best & unc) * (5**n), len(unc) * (2**n))
                unc -= best
                picks += 1
            self.assertTrue(low <= picks <= upper_bound(n))
