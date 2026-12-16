"""Independent rank and volume checks for phase-direction measurements."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
import unittest

if __package__:
    from .phase_drift import accuracy, moment, stencil, taps
else:
    from phase_drift import accuracy, moment, stencil, taps


def rows(k, r):
    # Each tick as coefficients of independent initial phases, then binomial drift.
    # A fixed additive offset translates the support and is tested separately.
    phase = [tuple(int(i == j) for j in range(k)) for i in range(k)]
    for _ in range(r+2):
        phase.append(tuple(map(sum, zip(*phase[-k:]))))
    return [row+tuple(comb(i, j) for j in range(r+1)) for i, row in enumerate(phase)]


def rank(matrix):
    # Fraction-free elimination over the rationals.
    basis = {}
    for row in matrix:
        for i in sorted(basis):
            if row[i]:
                p = basis[i]
                row = tuple(p[i]*x-row[i]*y for x, y in zip(row, p))
        j = next((j for j, x in enumerate(row) if x), None)
        if j is not None:
            basis[j] = row
    return len(basis)


def box_cdf(n, t):
    # Volume of the unit n-cube below sum(x) <= t, by inclusion/exclusion.
    return sum((-1)**j*comb(n, j)*max(t-j, F(0))**n
               for j in range(n+1))/factorial(n)


def sign_pattern_mass(n, minus):
    # First n-1 turns uniform, last equals minus their sum. Translate each
    # negative arc by half a turn. Slice the first n-1 dimensional box.
    center = F(n-1-minus*2, 2)
    mass = sum(box_cdf(n-1, center+2*i+F(1, 2))-box_cdf(n-1, center+2*i-F(1, 2))
               for i in range(-n, n+1))
    return mass / 2**(n-1)


class DriftTests(unittest.TestCase):
    def test_first_relation_and_missing_entries(self):
        for r in range(5):
            for k in (r+2, r+4, r+9):
                table = rows(k, r)
                n = len(table)
                coeffs = stencil(k, r)
                self.assertEqual(rank(table), n-1)
                self.assertEqual(len(taps(k, r)), 2*r+3)
                for col in zip(*table):
                    self.assertEqual(sum(a*b for a, b in zip(col, coeffs)), 0)
                for i, c in enumerate(coeffs):
                    self.assertEqual(rank(table[:i]+table[i+1:]), n-1-int(c == 0))
                support = [i for i, _ in taps(k, r)]
                self.assertEqual(rank([table[n-1-i] for i in support]), len(support))

    def test_affine_all_smaller_subsets(self):
        for k in (3, 4, 6):
            for table in (rows(k, 1), rows(k, 1)[::-1]):
                for sub in combinations(table, 4):
                    self.assertEqual(rank(sub), 4)

    def test_affine_offset_cancellation(self):
        for k in range(3, 8):
            phase = [F(j*j+1, 17) for j in range(k)]
            for _ in range(3):
                phase.append((F(3, 13)+sum(phase[-k:]))%1)
            for a, b in product((F(0), F(1, 7), F(2, 11)), repeat=2):
                shifted = [(x+a+b*i)%1 for i, x in enumerate(phase)]
                self.assertEqual(sum(c*shifted[i] for i, c in taps(k, 1))%1, 0)
                self.assertEqual(sum(c*shifted[i] for i, c in taps(k, 0))%1, ((1-k)*b)%1)

    def test_bit_masses(self):
        for n in (3, 5, 7, 9):
            for minus in range(n+1):
                self.assertEqual(sign_pattern_mass(n, minus),
                                 (1+(-1)**minus*moment(n))/2**n)
        self.assertEqual(accuracy(0), F(5, 8))
        self.assertEqual(accuracy(1), F(53, 96))
        self.assertEqual(accuracy(2), F(1, 2)+F(61, 2880))

    def test_overlapping_ends_excluded(self):
        with self.assertRaises(ValueError):
            stencil(3, 2)
