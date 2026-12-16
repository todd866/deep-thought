"""Exact local constructions. The seed names a group, never a private draw."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest


if __package__:
    from .square_clock import answers
else:
    from square_clock import answers


def draw(groups):
    for group in groups:
        for a, b in product(group, repeat=2):
            yield a, b, F(1, 4*len(group))


def noisy(t):
    for a, b in product(range(4), repeat=2):
        yield a, b, (1 + (-1)**(a//2 + b//2)*t)/16


class LabelTests(unittest.TestCase):
    def check_law(self, law, target):
        total = F(0)
        for i, j in product(range(3), repeat=2):
            rows, cols = Counter(), Counter()
            for a, b, p in law:
                row, col = answers(i, j, a, b)
                rows[row] += p
                cols[col] += p
                if row[j] == col[i]:
                    total += p
            for parity, marginal in enumerate((rows, cols)):
                self.assertEqual(marginal, {h: F(1, 4) for h in product(range(2), repeat=3)
                                            if sum(h)%2 == parity})
        self.assertEqual(total/9, target)

    def test_support(self):
        for groups, target in [
                ([(0, 1, 2, 3)], F(1, 2)),
                ([(0, 1), (2, 3)], F(2, 3)),
                ([(0, 1), (2,), (3,)], F(7, 9)),
                ([(0,), (1,), (2,), (3,)], F(8, 9))]:
            self.check_law(list(draw(groups)), target)

    def test_noise(self):
        for t in (F(0), F(40, 51), F(393, 500), F(1)):
            self.check_law(list(noisy(t)), F(1, 2)+t/6)

    def test_bob_parities(self):
        legal = [h for h in product(range(2), repeat=3) if sum(h)%2]
        for cols in product(legal, repeat=3):
            odd = sum(sum(row)%2 for row in zip(*cols))
            self.assertIn(odd, (1, 3))
