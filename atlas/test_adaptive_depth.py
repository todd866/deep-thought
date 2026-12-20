"""Exact posterior recursion and independent vote thresholds."""
from fractions import Fraction as Q
from functools import cache
from math import comb
from unittest import TestCase


def adaptive(probs, prior, rounds):
    @cache
    def solve(t, p, q):
        if not t:
            return min(p, q)
        return min(solve(t-1, p*r, q*(1-r)) + solve(t-1, p*(1-r), q*r)
                   for r in probs)
    return solve(rounds, prior, 1-prior)


def fixed(r, prior, t):
    return sum(comb(t, i) * min(prior*r**i*(1-r)**(t-i),
                                (1-prior)*r**(t-i)*(1-r)**i)
               for i in range(t+1))


class AdaptiveDepth(TestCase):
    def test_optimal_choice(self):
        for d in range(1, 5):
            for m in range(1, d+1):
                probs = [Q(1, 2) + Q(2**j-1, 2**(d+1)) for j in range(m+1)]
                for prior in (Q(1, 2), Q(1, 5), Q(2, 3)):
                    for t in range(5):
                        self.assertEqual(adaptive(probs, prior, t), fixed(probs[-1], prior, t))

    def test_first_success_including_even_votes(self):
        for b, expected in zip(range(5, 10), (121, 29, 7, 3, 1), strict=True):
            r = Q(1023 + 2**(b+1), 2048)
            first = next((n for n in range(expected+1) if fixed(r, Q(1, 2), n) <= Q(1, 4)), None)
            self.assertEqual(first, expected)
