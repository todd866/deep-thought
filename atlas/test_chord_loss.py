"""Exact finite checks of the quarter-turn distance obstruction."""
from fractions import Fraction as Q
from itertools import combinations
from unittest import TestCase


def squared(x, y):
    return sum((a-b)**2 for a, b in zip(x, y, strict=True))


def tips(n):
    origin = (1, 0)*n
    yield origin
    for j in range(n):
        for y in (-1, 1):
            yield origin[:2*j]+(0, y)+origin[2*j+2:]


def spread(points, image):
    ratios = [Q(squared(image[i], image[j]), squared(points[i], points[j]))
              for i, j in combinations(range(len(points)), 2)]
    return max(ratios)/min(ratios)


class ChordLoss(TestCase):
    def test_centered_simplex_reaches_finite_bound(self):
        for n in range(1, 10):
            N = 2*n
            x = list(tips(n))
            # These centered vectors lie in the (N-1)-dimensional zero-sum hyperplane.
            y = [(0,)*N] + [tuple(Q(int(i == j))-Q(1, N) for j in range(N)) for i in range(N)]
            self.assertTrue(all(sum(z) == 0 for z in y))
            e = spread(x, y)-1
            self.assertEqual(e, Q(1, N-1))
            self.assertEqual(N, (N-1)*(1+(N-1)*e**2))

    def test_sheared_projection(self):
        for n in range(2, 7):
            x = list(tips(n))
            y = [tuple(v+Q(i+1, 7)*p[-1] for i, v in enumerate(p[:-1])) for p in x]
            e = spread(x, y)-1
            self.assertGreaterEqual((2*n-1)*(1+(2*n-1)*e**2), 2*n)

    def test_large_threshold(self):
        for ratio, excluded in [(Q(10109, 10000), True), (Q(1011, 1000), False)]:
            self.assertEqual(1025*(1+2047*(ratio**2-1)**2) < 2048, excluded)
