"""Finite certificates for the two Fourier bounds used in BATH.md."""
from fractions import Fraction
from itertools import combinations
import unittest


def weight(r, a):
    return Fraction(a*r*r, a*a+r*r)


class BathTests(unittest.TestCase):
    def test_nearby_and_empty_bands(self):
        scales = [2**j for j in range(10)]
        for n in range(1, len(scales)+1):
            for subset in combinations(scales, n):
                for a in subset:
                    r = 2*a
                    self.assertGreaterEqual(weight(r, a), Fraction(r, 4))
                for lo, hi in zip(subset, subset[1:]):
                    # Evaluate the exact multiplier at twice the geometric mean.
                    r2 = 4*lo*hi
                    cost = 1+sum(Fraction(a*r2, a*a+r2) for a in subset)
                    self.assertLessEqual(cost, 11*lo)

    def test_dense_versus_sparse(self):
        # Finite truncations only lower-bound the infinite dense cost.
        for n in (2, 4, 8, 16):
            lo, hi, r = 2**n, 2**(3*n), 2**(2*n)
            far = [2**j for j in range(4*n+1) if not n < j < 3*n]
            sparse = 1+sum(weight(r, a) for a in far)
            self.assertLessEqual(sparse, 1+4*lo)
            self.assertEqual(weight(r, r), Fraction(r, 2))
