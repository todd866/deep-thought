"""Sequential E01,E02 vs averaged parallel updates on a three-link ring."""
from fractions import Fraction as F
from unittest import TestCase

START = [F(1, 3)] * 3


def e01(c, x):
    s, w = x[0] + x[1], c + 1
    return [c * s / w, s / w, x[2]]


def e02(c, x):
    s, w = x[0] + x[2], c + 1
    return [c * s / w, x[1], s / w]


def energy(c, x):
    return x[0] ** 2 / c + x[1] ** 2 + x[2] ** 2


def seq(c, x):
    return e02(c, e01(c, x))


def par(c, x):
    a, b = e01(c, x), e02(c, x)
    return [(u + v) / 2 for u, v in zip(a, b)]


def run_par(c, n):
    x = START[:]
    for _ in range(n):
        x = par(c, x)
    return x


class SlipSchedule(TestCase):
    def test_monotone(self):
        for c in (F(19, 10), F(2), F(21, 10)):
            for step in (seq, par):
                x, e = START[:], energy(c, START)
                for _ in range(12):
                    x = step(c, x)
                    self.assertEqual(sum(x), F(1))
                    self.assertLess(energy(c, x), e)
                    e = energy(c, x)

    def test_crossing(self):
        c = F(19, 10)
        self.assertLess(max(e01(c, START)), F(1, 2))
        self.assertGreaterEqual(seq(c, START)[0], F(1, 2))
        for n in (1, 2):
            self.assertLess(max(run_par(c, n)), F(1, 2))

    def test_parallel_threshold(self):
        cross = lambda c, lim: next((n for n in range(1, lim)
                                     if max(run_par(c, n)) >= F(1, 2)), None)
        self.assertEqual(cross(F(21, 10), 24), 3)
        self.assertIsNone(cross(F(2), 30))
    def test_all_short_schedules(self):
        from itertools import product
        def base(c, x):
            return [x[0]] + [(x[1] + x[2]) / 2] * 2
        for c in map(F, ('1', '13/7', '19/10', '2', '21/10', '4')):
            r = c / (1+c)
            bound = r*(1+2*r)/3
            self.assertEqual(seq(c, START)[0], bound)
            for moves in product((e01, e02, base, par), repeat=4):
                x = START
                for move in moves:
                    y = move(c, x)
                    self.assertEqual(sum(y), 1)
                    self.assertLessEqual(energy(c, y), energy(c, x))
                    self.assertLessEqual(max(y), bound)
                    x = y
