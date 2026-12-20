"""Finite controls. Threshold labels are opaque, independent of rational encoding."""
from cmath import exp
from math import isqrt, pi
from unittest import TestCase

from atlas.test_sparse_ear import hear


def pair(a, b):
    return b*b+a if a < b else a*a+a+b


def unpair(n):
    a = isqrt(n)
    r = n-a*a
    return (r, a) if r < a else (a, r-a)


def slot(k, q, i, m):
    return pair(k, pair(q, pair(i, m)))


def sample(x, n, k):
    # Reduce twice the timestamp modulo twice the period before conversion.
    def phase(j):
        period = 4 << (2*j)
        return 2*pi*((2*pow(4, n, period)+pow(2, k, period)) % period)/period
    return sum(a*exp(1j*phase(j)) for j, a in enumerate(x))


class BinaryReadTest(TestCase):
    def test_channels(self):
        for n in range(2000):
            k, rest = unpair(n)
            q, rest = unpair(rest)
            i, m = unpair(rest)
            self.assertEqual(slot(k, q, i, m), n)
            self.assertLessEqual(k, n)
            self.assertLessEqual(m, n)

    def test_return_and_tail_bound(self):
        x = [2**-j*exp(1j*j) for j in range(20)]
        for n in range(25):
            k = unpair(n)[0]
            error = abs(sample(x, n, k)-hear(x, 2**(k-1)))
            self.assertLessEqual(error, 2*sum(map(abs, x[n:]))+1e-12)

    def test_zero_threshold_tie_can_flicker(self):
        # At s=1 the first tone is -1. A bias of 1 cancels it exactly.
        bits = []
        for m in range(2, 10):
            n = slot(1, 0, 2, m)
            bits.append(sample([1], n, 1).real+1+(-1)**m/m > 0)
        self.assertEqual(bits, [True, False]*4)

    def test_separation_after_noisy_returns(self):
        for i in range(6):
            for m in range(5, 10):
                n = slot(1, 0, i, m)
                for sign in (-1, 1):
                    self.assertEqual(sample([sign], n, 1).real+sign/m > 0, sign < 0)
