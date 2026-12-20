"""Exact Fraction ladder check: late read vs maximal likelihood ratio."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from unittest import TestCase

POOL = tuple(Q(r) for r in (2, 3, 4, 8, 16, 64, 256))
LENGTH = 4


def ladder_ok(schedule):
    return all(b >= a ** 2 for a, b in zip(schedule, schedule[1:]))


def max_lr(schedule, start, budget):
    """Maximum over stopping, reading and moving, with each observation favourable."""
    @cache
    def solve(pos, rem):
        if rem == 0:
            return Q(1)
        best = max(Q(1), schedule[pos] * solve(pos, rem-1))
        if pos + 1 < len(schedule):
            best = max(best, solve(pos+1, rem-1))
        return best

    return solve(start, budget)


class Ladder(TestCase):
    def test_length_four_iff_ladder_square(self):
        for schedule in product(POOL, repeat=LENGTH):
            ok = all(max_lr(schedule, i, b) == schedule[i+b-1]
                     for i in range(LENGTH) for b in range(1, LENGTH-i+1))
            self.assertEqual(ok, ladder_ok(schedule), schedule)

    def test_exact_and_near_miss(self):
        exact = tuple(map(Q, (2, 4, 16, 256)))
        miss = tuple(map(Q, (2, 4, 15, 256)))
        self.assertTrue(ladder_ok(exact))
        self.assertFalse(ladder_ok(miss))
        self.assertEqual(max_lr(miss, 0, 2), miss[1])
        self.assertGreater(max_lr(miss, 1, 2), miss[2])
        self.assertEqual(max_lr(miss, 1, 2), Q(16))
