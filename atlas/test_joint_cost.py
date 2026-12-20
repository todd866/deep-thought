"""Exact Fraction dynamic programming for tree joint read budgets."""
from fractions import Fraction as F
from functools import cache
from math import comb
from unittest import TestCase


def p_correct(D, m):
    s = F(2**m - 1, 2**D)
    return (F(1) + s) / 2


def one_final_error(D, level, prior, reads=1):
    r = p_correct(D, level)
    return sum(
        comb(reads, i)
        * min(
            prior * r**i * (1 - r) ** (reads - i),
            (1 - prior) * r ** (reads - i) * (1 - r) ** i,
        )
        for i in range(reads + 1)
    )


def joint_min_error(D, budget, prior):
    @cache
    def solve(m, t, p, q):
        if t == 0:
            return min(p, q)
        best = min(p, q)
        r = p_correct(D, m)
        best = min(
            best,
            solve(m, t - 1, p * (1 - r), q * r)
            + solve(m, t - 1, p * r, q * (1 - r)),
        )
        if m < D:
            best = min(best, solve(m + 1, t - 1, p, q))
        return best

    return solve(1, budget, prior, 1 - prior)


class JointCost(TestCase):
    def test_single_final_read_through_depth_six(self):
        priors = (F(1, 2), F(1, 3), F(4, 5))
        for D in range(1, 7):
            for B in range(1, D + 1):
                for prior in priors:
                    with self.subTest(D=D, B=B, prior=prior):
                        want = one_final_error(D, B, prior)
                        got = joint_min_error(D, B, prior)
                        self.assertEqual(got, want)

    def test_extra_budget_beats_one_deep_read(self):
        D, B = 3, 5
        prior = F(1, 2)
        deep = one_final_error(D, D, prior)
        got = joint_min_error(D, B, prior)
        self.assertLess(got, deep)
