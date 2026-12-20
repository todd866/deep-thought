"""Wrapped three-link slip schedule with exact Fractions."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, energy, par

HALF = F(1, 2)
C = F(19, 10)


def base(c, x):
    return [x[0], (x[1] + x[2]) / 2, (x[1] + x[2]) / 2]


def wrap(x):
    return [v - 1 if v > HALF else v for v in x]


def step(move, c, x):
    return wrap(move(c, x))


MOVES = (e01, e02, base, par)


class WrappedSlipTest(TestCase):
    def test_wrap_strict_keeps_ties(self):
        self.assertEqual(wrap([HALF, F(51, 100), -HALF]), [HALF, F(-49, 100), -HALF])

    def test_sequential_slip_and_four_move_closure(self):
        for pair in ((e01, e02), (e02, e01)):
            x = START[:]
            for move, expected_sum in zip(pair, (1, 0)):
                y = step(move, C, x)
                self.assertEqual(sum(y), expected_sum)
                self.assertTrue(all(abs(v) < HALF for v in y))
                self.assertLessEqual(energy(C, y), energy(C, x))
                x = y
            for tail in product(MOVES, repeat=4):
                cur = x
                for move in tail:
                    nxt = step(move, C, cur)
                    self.assertEqual(sum(nxt), 0)
                    self.assertTrue(all(abs(v) < HALF for v in nxt))
                    self.assertLessEqual(energy(C, nxt), energy(C, cur))
                    cur = nxt

    def test_parallel_keeps_sum_one_for_fifteen_steps(self):
        x = START[:]
        for _ in range(15):
            y = step(par, C, x)
            self.assertEqual(sum(y), 1)
            self.assertTrue(all(abs(v) < HALF for v in y))
            self.assertLessEqual(energy(C, y), energy(C, x))
            x = y

    def test_first_move_boundary(self):
        self.assertEqual(step(e01, F(3), START)[0], HALF)
        self.assertEqual(sum(step(e01, F(4), START)), 0)

    def test_shared_tail(self):
        for c in (C, F(2)):
            a = step(e02, c, step(e01, c, START))
            b = step(par, c, step(par, c, START))
            for _ in range(32):
                self.assertEqual((sum(a), sum(b)), (0, 1))
                a, b = step(par, c, a), step(par, c, b)
