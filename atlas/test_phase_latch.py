"""Exhaust the reversible rule on three rows of a four-column ring."""
from itertools import product
from unittest import TestCase


def parity(x, n):
    return sum(row[n] for row in x) % 2


def exchange(x, j):
    d = parity(x, 0) ^ parity(x, 1)
    return tuple(tuple(a ^ (d if i == j and n < 2 else 0)
                       for n, a in enumerate(row)) for i, row in enumerate(x))


def advance(x, j):
    return tuple(row[1:] + row[:1] for row in exchange(x, j))


def flip(x, i):
    return tuple(tuple(a ^ (r == i) for a in row) for r, row in enumerate(x))


class LatchTest(TestCase):
    def test_ring(self):
        for x in product(product((0, 1), repeat=4), repeat=3):
            for j in range(3):
                y = advance(x, j)
                self.assertEqual(exchange(tuple(r[-1:] + r[:-1] for r in y), j), x)
                self.assertEqual([parity(y, n) for n in range(4)],
                                 [parity(x, n) for n in (0, 2, 3, 1)])
                for i in range(3):
                    self.assertEqual(advance(flip(x, i), j), flip(y, i))
