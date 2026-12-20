"""Exhaust all signs and all small rational linear mixtures."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

WORDS = list(product((-1, 1), repeat=3))


def radius(points):
    return min(max(abs(x-u), abs(y-v)) for (x, y), (u, v) in combinations(points, 2))/2


class PhaseThreeTest(TestCase):
    def test_pairwise(self):
        linear, mixed = [], []
        for a, b, c in WORDS:
            linear.append((F(a+2*b, 3), F(c)))
            point = (F(3*a+b-a*c+b*c, 4), F(a+b+a*c-3*b*c, 4))
            self.assertEqual(point, (a, b) if c < 0 else (F(a+b, 2), F(a-b, 2)))
            mixed.append(point)
        self.assertEqual(set(mixed), set(product((-1, 0, 1), repeat=2))-{(0, 0)})
        self.assertEqual(radius(linear), F(1, 3))
        self.assertEqual(radius(mixed), F(1, 2))

    def test_rational_matrices(self):
        for q in (3, 6):
            rows = [p for p in product(range(-q, q+1), repeat=3) if sum(map(abs, p)) <= q]
            diffs = list(product((-1, 0, 1), repeat=3))[14:]
            masks = {sum(1 << i for i, d in enumerate(diffs)
                         if 3*abs(sum(a*b for a, b in zip(row, d))) > q)
                     for row in rows}
            self.assertFalse(any(x | y == (1 << len(diffs))-1 for x, y in product(masks, repeat=2)))
