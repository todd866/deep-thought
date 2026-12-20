"""Fraction checks for root-sign coin reports under equal priors."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from unittest import TestCase


def sign_prob(N, t, k):
    p = Q(N + 1, 2 * N)
    q = Q(N - 1, 2 * N)
    return Q(comb(t, k)) * p**k * q ** (t - k)


def bayes_error(N, t):
    err = Q(0)
    for k in range(t + 1):
        err += min(sign_prob(N, t, k), sign_prob(N, t, t - k))
    return err / 2


def bayes_error_words(N, t):
    p = Q(N + 1, 2 * N)
    q = Q(N - 1, 2 * N)
    err = Q(0)
    for bits in product((0, 1), repeat=t):
        k = sum(bits)
        err += min(p**k * q ** (t - k), p ** (t - k) * q**k)
    return err / 2


def majority_error(N, t):
    p = Q(N + 1, 2 * N)
    q = Q(N - 1, 2 * N)
    err = Q(0)
    for bits in product((0, 1), repeat=t):
        k = sum(bits)
        plus = p**k * q ** (t - k)
        minus = p ** (t - k) * q**k
        if 2 * k > t:
            err += Q(1, 2) * minus
        elif 2 * k < t:
            err += Q(1, 2) * plus
        else:
            err += Q(1, 4) * (plus + minus)
    return err


def pinch(N, t):
    return Q(N * N - 1, N * N) ** t


def half_majority_tail(N):
    t = N * N
    half = t // 2
    tail = sum(sign_prob(N, t, k) for k in range(half + 1))
    return tail - sign_prob(N, t, half) / 2


class RootCoinTest(TestCase):
    def test_independent_reports(self):
        for depth in range(1, 6):
            n = 2**depth
            with self.subTest(n=n):
                for t in range(11):
                    err = bayes_error_words(n, t)
                    self.assertEqual(err, bayes_error(n, t))
                    self.assertEqual(err, majority_error(n, t))
                    bt = pinch(n, t)
                    self.assertLessEqual(bt, 4 * err * (1 - err))
                    self.assertLessEqual(4 * err * err, bt)

    def test_binomial_at_square_horizon(self):
        for n in (2, 4, 8, 16, 32):
            with self.subTest(n=n):
                self.assertEqual(bayes_error(n, n * n), half_majority_tail(n))
