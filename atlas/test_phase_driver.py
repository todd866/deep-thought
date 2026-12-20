"""Exact rational checks on periodic and single-defect orbits."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase


def kick(x):
    return (17*x-15*max(-1, min(1, 3*x)))/4


def step(pair):
    a, b = pair
    return b, kick(b)-a


def back(pair):
    a, b = pair
    return kick(a)-b, a


def periodic(w, n):
    size = len(w)
    tail = sum(F(w[(n-k) % size]+w[(n+k) % size], 4**k)
               for k in range(1, size+1))
    return w[n % size]+tail/(1-F(1, 4**size))


class ReversibleDriverTest(TestCase):
    def test_all_periods_through_six(self):
        for size in range(1, 7):
            for w in product((-1, 1), repeat=size):
                p = start = periodic(w, -1), periodic(w, 0)
                for b in w:
                    self.assertGreaterEqual(b*p[1], F(1, 3))
                    self.assertLessEqual(abs(p[1]), F(5, 3))
                    self.assertEqual(back(step(p)), p)
                    p = step(p)
                self.assertEqual(p, start)

    def test_single_flip(self):
        base = -F(5, 3)
        for n in (0, 1, 10, 40, 100):
            p = base+F(2, 4**(n+1)), base+F(2, 4**n)
            for t in range(n+5):
                self.assertEqual(p[1], base+F(2, 4**abs(n-t)))
                self.assertEqual(p[1] > 0, t == n)
                p = step(p)

    def test_inverse_inside_and_outside_coding_region(self):
        for p in product((F(i, 6) for i in range(-12, 13)), repeat=2):
            self.assertEqual(step(back(p)), p)
            self.assertEqual(back(step(p)), p)
