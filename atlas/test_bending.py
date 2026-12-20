"""Exact rational checks for clamped cubic bending cost and flat curvature."""
from fractions import Fraction as Q
from itertools import zip_longest
import unittest


def add(p, q):
    return [a + b for a, b in zip_longest(p, q, fillvalue=Q(0))]

def mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out

def deriv(p):
    return [i * c for i, c in enumerate(p)][1:] or [Q(0)]

def ev(p, x):
    return sum((c * x**i for i, c in enumerate(p)), Q(0))

def int0(p, L):
    return sum((c * L**(i + 1) / (i + 1) for i, c in enumerate(p)), Q(0))

def energy(p, L):
    p2 = deriv(deriv(p))
    return int0(mul(p2, p2), L)

def cubic(L, A):
    return mul([Q(0), Q(0), A / (L * L)], [-L, Q(1)])

def bubble(L):
    t = mul([Q(0), Q(1)], [-L, Q(1)])
    return mul(t, t)

def curvature(L, A):
    denom = 1 + L * L
    return (Q(1) / denom - A * A) / denom


class BendingCost(unittest.TestCase):
    def test_cubic_boundary_and_energy(self):
        cases = [(Q(1), Q(1)), (Q(3, 4), Q(4, 5)), (Q(2, 5), Q(-7, 3)), (Q(5, 2), Q(0))]
        for L, A in cases:
            p0 = cubic(L, A)
            self.assertEqual((ev(p0, Q(0)), ev(deriv(p0), Q(0))), (0, 0))
            self.assertEqual((ev(p0, L), ev(deriv(p0), L)), (0, A))
            self.assertEqual(energy(p0, L), 4 * A * A / L)

    def test_perturbation_energy_gap(self):
        qs = [
            [Q(0)], [Q(1)], [Q(-3, 5)], [Q(1), Q(-2)],
            [Q(2, 3), Q(-1, 2), Q(5)], [Q(0), Q(1), Q(0), Q(-4, 7), Q(3, 2)],
        ]
        for L, A in [(Q(1), Q(1)), (Q(3, 4), Q(4, 5)), (Q(5, 3), Q(-2, 7))]:
            p0, b = cubic(L, A), bubble(L)
            for q in qs:
                h = mul(b, q)
                p = add(p0, h)
                self.assertEqual((ev(p, Q(0)), ev(deriv(p), Q(0)), ev(p, L), ev(deriv(p), L)), (0, 0, 0, A))
                self.assertEqual(int0(mul(deriv(deriv(p0)), deriv(deriv(h))), L), 0)
                gap = energy(p, L) - energy(p0, L)
                self.assertEqual(gap, energy(h, L))
                self.assertTrue(gap > 0 if any(q) else gap == 0)

    def test_flat_curvature_point(self):
        L, A = Q(3, 4), Q(4, 5)
        self.assertEqual(curvature(L, A), 0)
        self.assertEqual(curvature(L, -A), 0)
        self.assertEqual(energy(cubic(L, A), L), Q(256, 75))
        self.assertGreater(curvature(L, A - Q(1, 100)), 0)
        self.assertLess(curvature(L, A + Q(1, 100)), 0)
