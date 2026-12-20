"""Exact centred cube for the first n moments controlled by the first n modes."""
from fractions import Fraction as Q
import unittest


def inverse(n):
    nodes = [Q(1, 25**i) for i in range(n)]
    for i, x in enumerate(nodes):
        coeff = [1/x]
        for j, y in enumerate(nodes):
            if i == j:
                continue
            coeff = [(a-y*b)/(x-y) for a, b in zip([0]+coeff, coeff+[0])]
        yield coeff


def radius(n):
    return 1/max(sum(map(abs, row)) for row in inverse(n))


class MomentTest(unittest.TestCase):
    def test_inverse(self):
        for n in range(1, 10):
            for i, row in enumerate(inverse(n)):
                for j in range(n):
                    self.assertEqual(sum(a*Q(1, 25**(j*(k+1))) for k, a in enumerate(row)),
                                     int(i == j))

    def test_worst_corner(self):
        for n in range(1, 10):
            r = radius(n)
            rows = list(inverse(n))
            extreme = max(rows, key=lambda row: sum(map(abs, row)))
            y = [r if x >= 0 else -r for x in extreme]
            x = [sum(a*b for a,b in zip(row, y)) for row in rows]
            self.assertEqual(max(map(abs, x)), 1)
            self.assertEqual([sum(v*Q(1, 25**(j*(k+1))) for j,v in enumerate(x))
                              for k in range(n)], y)
