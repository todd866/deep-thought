"""Exact arithmetic on the likelihood pairs of the three-reading selector."""
from fractions import Fraction
from itertools import product
from math import comb
from unittest import TestCase
from atlas.test_selector_reuse import pair


def odds():
    return {Fraction(a,b) if b else None for a,b in pair(1)}


def append(x, y):
    return None if x is None or y is None else x*y


def threshold(n):
    return next(k for k in range(2*n+1) if 3**k > 2**(3*n))


class TestStream(TestCase):
    def test_all_count_separators(self):
        for n in range(1,51):
            k = threshold(n)
            self.assertTrue(n < k <= 2*n)
            for i in range(n):
                for j in range(i+1,n+1):
                    suffix = k-j
                    self.assertTrue(0 <= suffix <= 2*n)
                    self.assertLess(3**(i+suffix), 2**(3*n))
                    self.assertGreater(3**(j+suffix), 2**(3*n))

    def test_histogram_count(self):
        states = {Fraction(1)}
        values = odds()
        self.assertEqual(values, {None, Fraction(1,2), Fraction(3,2),
                                 Fraction(3,4), Fraction(5,4), Fraction(7,6)})
        for n in range(1,17):
            states = {append(x,y) for x,y in product(states,values)}
            self.assertEqual(len(states),1+comb(n+4,4))

    def test_explicit_common_suffixes(self):
        # Adjacent finite likelihoods are separated by odds 3^j / 2^k,
        # realised by j readings 010 and k-j readings 001.
        states = {Fraction(1)}
        for n in range(1,6):
            states = {a*b for a in states for b in odds() if b}
            ratios = sorted(states)
            for low, high in zip(ratios,ratios[1:]):
                for j in range(5000):
                    a = 3**j
                    k = max(j, (a*low.numerator//low.denominator).bit_length())
                    if a*high.numerator > 2**k*high.denominator:
                        self.assertTrue(low*a < 2**k < high*a)
                        break
                else:
                    self.fail((low,high))
