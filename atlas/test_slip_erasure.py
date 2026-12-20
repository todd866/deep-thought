"""Hidden state erasure under opposite zero-sum kicks on a three-link ring."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par

HALF = F(1, 2)
C_PREP, C_DELAY, C_PROBE = F(9, 5), F(3, 2), F(7, 3)
TARGET = [F(3, 7), F(2, 7), F(2, 7)]


def add(x, d):
    return [u + v for u, v in zip(x, d)]


class SlipErasureTest(TestCase):
    def run_opposite(self, n, eps):
        l, r = e01(C_PREP, START), e02(C_PREP, START)
        self.assertEqual((l[0], r[0]), (F(3, 7), F(3, 7)))
        self.assertTrue(all(abs(v) < HALF for v in l + r))
        dl, dr = (F(0), eps, -eps), (F(0), -eps, eps)
        for _ in range(n):
            l, r = par(C_DELAY, l), par(C_DELAY, r)
            self.assertEqual((l[0], r[0]), (F(3, 7), F(3, 7)))
            self.assertTrue(all(abs(v) < HALF for v in l + r))
            l, r = add(l, dl), add(r, dr)
            self.assertEqual((l[0], r[0]), (F(3, 7), F(3, 7)))
            self.assertEqual((sum(l), sum(r)), (1, 1))
            self.assertTrue(all(abs(v) < HALF for v in l + r))
        return l, r

    def test_exact_erasure_and_half_budget(self):
        for n in range(1, 11):
            a = F(7, 10) ** n
            e = a / (70 * (1 - a))
            l, r = self.run_opposite(n, e)
            self.assertEqual(l, TARGET)
            self.assertEqual(r, TARGET)
            lh, rh = self.run_opposite(n, e / 2)
            self.assertLess(lh[1], F(2, 7))
            self.assertGreater(rh[1], F(2, 7))
            self.assertEqual(F(2, 7) - lh[1], rh[1] - F(2, 7))

    def test_matches_delayed_probe_threshold(self):
        for n in range(1, 11):
            a = F(7, 10) ** n
            e = a / (70 * (1 - a))
            a_prev = F(7, 10) ** (n - 1)
            self.assertEqual(e, a_prev / (100 - 70 * a_prev))
            l, _ = self.run_opposite(n - 1, e)
            probe = add(e02(C_PROBE, l), (-e, e, F(0)))
            self.assertEqual((probe[0], sum(probe)), (HALF, 1))
            self.assertTrue(all(abs(v) < HALF for v in probe[1:]))

    def test_matched_kicks_and_reverse_log(self):
        e = F(1, 200)
        kicks = [(0, e, -e), (e, 0, -e), (-e, e, 0)] * 5
        initial = [e01(C_PREP, START), e02(C_PREP, START)]
        states = initial
        for d in kicks:
            states = [add(par(C_DELAY, state), d) for state in states]
            self.assertEqual(states[0][0], states[1][0])
            self.assertNotEqual(*states)
        for observed, original in zip(states, initial):
            for d in reversed(kicks):
                b = [v - u for v, u in zip(observed, d)]
                m = sum(b)
                z = F(10, 3) * b[0] - m
                gap = F(10, 7) * (b[1] - b[2])
                observed = [z, (m - z + gap) / 2, (m - z - gap) / 2]
            self.assertEqual(observed, original)
