"""Delayed common probe after noisy parallel holds on a three-link ring."""
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par

HALF = F(1, 2)
C_PREP, C_DELAY, C_PROBE = F(9, 5), F(3, 2), F(7, 3)


def add(x, d):
    return [u + v for u, v in zip(x, d)]


def wrap(x):
    return [v - 1 if v > HALF else (v + 1 if v < -HALF else v) for v in x]


class SlipDelayTest(TestCase):
    def test_noisy_delay_and_probe(self):
        l0, r0 = e01(C_PREP, START), e02(C_PREP, START)
        self.assertEqual((l0[0], r0[0]), (F(3, 7), F(3, 7)))
        self.assertTrue(all(abs(v) < HALF for v in l0 + r0))
        e = F(1, 200)
        kicks = tuple(permutations((e, F(0), -e)))
        self.assertEqual(len(kicks), 6)
        self.assertTrue(all(sum(d) == 0 for d in kicks))
        for n in (0, 1, 2):
            a = F(7, 10) ** n
            margin = a / 30 - e * (10 - 7 * a) / 3
            lz, rz = [], []
            for seq in product(kicks, repeat=n + 1):
                l, r = l0, r0
                for d in seq[:-1]:
                    l, r = par(C_DELAY, l), par(C_DELAY, r)
                    self.assertEqual(l[0], r[0])
                    self.assertTrue(all(abs(v) < HALF for v in l + r))
                    l, r = add(l, d), add(r, d)
                    self.assertEqual(l[0], r[0])
                    self.assertEqual((sum(l), sum(r)), (1, 1))
                    self.assertTrue(all(abs(v) < HALF for v in l + r))
                lp, rp = add(e02(C_PROBE, l), seq[-1]), add(e02(C_PROBE, r), seq[-1])
                self.assertEqual((sum(lp), sum(rp)), (1, 1))
                self.assertGreater(lp[0], HALF)
                self.assertLess(rp[0], HALF)
                self.assertTrue(all(abs(v) < HALF for v in lp[1:] + rp))
                lw, rw = wrap(lp), wrap(rp)
                self.assertEqual((sum(lw), sum(rw)), (0, 1))
                self.assertTrue(all(abs(v) < HALF for v in lw + rw))
                lz.append(lp[0])
                rz.append(rp[0])
            self.assertEqual((min(lz), max(rz)), (HALF + margin, HALF - margin))

    def test_sharp_threshold(self):
        l0, r0 = e01(C_PREP, START), e02(C_PREP, START)
        for n in range(9):
            a = F(7, 10) ** n
            e = a / (100 - 70 * a)
            l, r = l0, r0
            for _ in range(n):
                l, r = add(par(C_DELAY, l), (F(0), e, -e)), add(par(C_DELAY, r), (F(0), e, -e))
                self.assertEqual(l[0], r[0])
                self.assertTrue(all(abs(v) < HALF for v in l + r))
            lp = add(e02(C_PROBE, l), (-e, e, F(0)))
            self.assertEqual((lp[0], sum(lp)), (HALF, 1))
            self.assertTrue(all(abs(v) < HALF for v in lp[1:]))

    def test_first_failed_delay_at_one_in_two_hundred(self):
        e = F(1, 200)
        state = e01(C_PREP, START)
        for n in range(4):
            trial = add(e02(C_PROBE, state), (-e, e, F(0)))
            self.assertEqual(sum(wrap(trial)), int(n == 3))
            state = add(par(C_DELAY, state), (0, e, -e))
