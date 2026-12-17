"""Exact checks of phase-rotation symmetry and low-order Fourier marginals."""
import unittest
from itertools import combinations, product
from fractions import Fraction as F


def lattice(d):
    a = [1]*(d-1)
    b = [2**i for i in range(d-1)]
    return a+[-sum(a)], b+[-sum(b)]


class BlindPair(unittest.TestCase):
    def test_projection(self):
        for d in range(3, 14):
            a, b = lattice(d)
            self.assertEqual((sum(a), sum(b)), (0, 0))
            for i, j in combinations(range(d), 2):
                self.assertNotEqual(a[i]*b[j], a[j]*b[i])
            for n in (2, 5, 12):
                spectrum = {}
                for p, q in product(range(1-n, n), repeat=2):
                    key = tuple(p*x+q*y for x,y in zip(a,b))
                    self.assertNotIn(key, spectrum)
                    spectrum[key] = F((n-abs(p))*(n-abs(q)), n*n)
                    if p or q:
                        self.assertLessEqual(key.count(0), 1)
                self.assertEqual(spectrum[(0,)*d], 1)
                self.assertEqual(sum(spectrum.values()), n*n)

    def test_vanishing_mixture(self):
        for m in (2, 4, 8, 16, 32):
            h = m**4
            # Exact squared Fourier mass on the quadrant 1..h in both indices.
            one_axis = sum_squares(2*h-1)-sum_squares(h-1)
            mass = F(one_axis**2, m*m*(2*h)**4)
            self.assertGreaterEqual(mass/h, F(m*m, 16))


def sum_squares(n):
    return n*(n+1)*(2*n+1)//6
