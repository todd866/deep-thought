"""Exact detuning comparisons. Frequencies are angular, in radians per unit."""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
from unittest import TestCase


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def ratio(primes, signs):
    a = prod(p for p,s in zip(primes,signs) if s > 0)
    b = prod(p for p,s in zip(primes,signs) if s < 0)
    return Q(max(a,b),min(a,b))


def minima(primes):
    best = {}
    for signs in product((-1,0,1),repeat=len(primes)):
        if next((x for x in signs if x),0) != 1:
            continue
        k = sum(map(abs,signs))
        r = ratio(primes,signs)
        if k not in best or r < best[k][0]:
            best[k] = r,signs
    return best


P = (2,3,5,7,11,13,17,19,97,277)


class PrimeBeat(TestCase):
    def test_spectrum(self):
        self.assertTrue(all(map(prime,P)))
        best = minima(P)
        self.assertEqual(best[2][0],Q(19,17))
        self.assertEqual(min(best[k][0] for k in range(1,10)),Q(1939,1938))
        self.assertEqual(best[10],(Q(510511,510510),(1,)*7+(-1,)*3))
        self.assertTrue(all(best[k][0]>best[10][0] for k in range(1,10)))
        # log(19/17) >= 2/19 and log(510511/510510) <= 1/510510.
        self.assertGreater(Q(2,19)*510510,50000)

    def test_larger_witness(self):
        a = (2,3,5,7,11,13,17,19,23,29)
        b = (331,571,34231)
        self.assertTrue(all(map(prime,a+b)))
        self.assertEqual(len(set(a+b)),13)
        self.assertEqual(prod(b),prod(a)+1)
        self.assertEqual(prod(a),6469693230)

    def test_observation(self):
        # First harmonic complex exponential has exact zero mean on two antipodes.
        for k in (3,5,10):
            for omitted in range(k):
                counts = {}
                for x in product((0,1),repeat=k):
                    key = x[:omitted]+x[omitted+1:]
                    counts[key] = counts.get(key,0)+(-1)**sum(x)
                self.assertEqual(set(counts.values()),{0})
