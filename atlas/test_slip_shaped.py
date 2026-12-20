"""Shaped two-step schedule for noisy three-link slip writing."""
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par

HALF = F(1, 2)
R1, R2 = F(29, 40), F(20, 31)
EPS = F(1, 62)


def c_of(r):
    return r / (1 - r)


def add(x, d):
    return [a + b for a, b in zip(x, d)]


def wrap(x):
    return [v - 1 if v > HALF else (v + 1 if v < -HALF else v) for v in x]


def disc(e):
    return 1 - 62 * e + 48 * e * e


class SlipShapedTest(TestCase):
    def test_shaped_schedule_all_36_noise_pairs(self):
        c1, c2 = c_of(R1), c_of(R2)
        self.assertEqual((c1, c2), (F(29, 11), F(20, 11)))
        kicks = tuple(permutations((EPS, F(0), -EPS)))
        pairs = list(product(kicks, repeat=2))
        self.assertEqual(len(pairs), 36)
        seq_z, par_z = [], []
        for d1, d2 in pairs:
            s1 = add(e01(c1, START), d1)
            p1 = add(par(c1, START), d1)
            for state in (s1, p1):
                self.assertEqual(sum(state), 1)
                self.assertTrue(all(abs(v) < HALF for v in state))
            s2 = add(e02(c2, s1), d2)
            p2 = add(par(c2, p1), d2)
            self.assertGreater(s2[0], HALF)
            self.assertTrue(all(abs(v) < HALF for v in p2))
            sw, pw = wrap(s2), wrap(p2)
            self.assertEqual((sum(sw), sum(pw)), (0, 1))
            self.assertTrue(all(abs(v) < HALF for v in sw))
            self.assertTrue(all(abs(v) < HALF for v in pw))
            seq_z.append(s2[0])
            par_z.append(p2[0])
        self.assertEqual(min(seq_z), F(2885, 5766))
        self.assertEqual(max(par_z), F(1441, 2883))

    def test_discriminant_sign(self):
        self.assertEqual(disc(F(1, 62)), F(12, 961))
        self.assertGreater(disc(F(1, 62)), 0)
        self.assertEqual(disc(F(1, 61)), F(-13, 3721))
        self.assertLess(disc(F(1, 61)), 0)

    def test_common_read(self):
        kicks = tuple(permutations((F(1, 100), F(0), F(-1, 100))))
        for d, f in product(kicks, repeat=2):
            a = add(e01(c_of(R1), START), d)
            b = add(par(c_of(R1), START), d)
            self.assertEqual(a[0], b[0])
            self.assertEqual(b[1] - a[1], F(3, 40))
            for t, expected in ((a, 0), (b, 1)):
                state = wrap(add(e02(c_of(R2), t), f))
                self.assertEqual(sum(state), expected)
                for kick in kicks:
                    state = wrap(add(par(F(3, 2), state), kick))
                    self.assertEqual(sum(state), expected)
