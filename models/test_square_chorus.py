"""Exact circle integration with rational rotations and squared radii."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import unittest


def average(factors, law):
    # Factors are a + b R cos(theta) + c R sin(theta).
    poly = {(0, 0): F(1)}
    for row in factors:
        nxt = {}
        for (i, j), v in poly.items():
            for w, key in zip(row, ((i, j), (i+1, j), (i, j+1)), strict=True):
                nxt[key] = nxt.get(key, 0)+v*w
        poly = nxt
    result = F(0)
    for (i, j), v in poly.items():
        if i%2 or j%2:
            continue
        k = (i+j)//2
        angular = F(factorial(i)*factorial(j),
                    4**k*factorial(i//2)*factorial(j//2)*factorial(k))
        result += v*angular*sum(weight*r2**k for weight, r2 in law)
    return result


def weights(x, y):
    assert x*x+y*y == 1
    return [(F(1, 5), x/5, -y/5), (F(1, 5), y/5, x/5), (F(3, 5), -(x+y)/5, (y-x)/5)]


STEADY = [(F(1), F(1, 2))]
BURST = [(F(1, 2), 0), (F(1, 2), 1)]


class Chorus(unittest.TestCase):
    def test_all_preparation_words(self):
        settings = [weights(F(1), F(0)), weights(F(3, 5), F(4, 5)),
                    weights(F(0), F(-1))]
        for n in range(1, 4):
            total = 0
            for word in product(*settings[:n]):
                p = average(word, STEADY)
                self.assertEqual(p, average(word, BURST))
                total += p
            self.assertEqual(total, 1)

    def test_fourth_reading(self):
        # Sum the outcome law of the four actual Y readings.
        for law, expected in ((STEADY, F(3, 32)), (BURST, F(3, 16))):
            value = F(0)
            for outcomes in product((-1, 1), repeat=4):
                rows = [(F(5-y, 10), 0, F(-y, 10)) for y in outcomes]
                term = average(rows, law)
                for y in outcomes:
                    term *= -5*y-1
                value += term
            self.assertEqual(value, expected)

    def test_direction_and_dilution(self):
        first = weights(F(1), F(0))
        for x, y in [(0, 1), (0, -1), (1, 0), (F(3, 5), F(4, 5))]:
            second = weights(F(x), F(y))
            for n in (1, 2, 10, 1000):
                law = [(F(1), F(1, n))]
                u = average([first[0], second[1]], law)
                v = average([first[1], second[0]], law)
                self.assertEqual((u-v)/4, F(y, 100*n))
                self.assertEqual((u+v)/8, F(1, 100))

    def test_enumerated_phase_banks(self):
        # Independent quarter turns have the same first circular moment as
        # independent uniform angles. Adding a uniform global rotation keeps R.
        axes = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        for sizes in [(1,), (1, 1), (1, 1, 1, 1), (1, 2, 4, 8)]:
            law = []
            for bank in product(axes, repeat=len(sizes)):
                x, y = (sum(w*v for w, v in zip(sizes, axis, strict=True))
                        for axis in zip(*bank))
                law.append((F(1, 4**len(sizes)), F(x*x+y*y, sum(sizes)**2)))
            first, second = weights(F(1), F(0)), weights(F(0), F(1))
            u = average([first[0], second[1]], law)
            v = average([first[1], second[0]], law)
            self.assertEqual((u-v)/4, F(sum(w*w for w in sizes), 100*sum(sizes)**2))
