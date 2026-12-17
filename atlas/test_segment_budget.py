"""Exact angular moments on axes and cube diagonals, through degree four."""
from fractions import Fraction as F
from itertools import product
import unittest


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def directions():
    for i in range(3):
        for sign in (-1, 1):
            yield tuple(sign * int(i == j) for j in range(3)), F(1, 15)
    for v in product((-1, 1), repeat=3):
        yield v, F(3, 40)


def split(g):
    total = parallel = 0
    for e, weight in directions():
        ge = tuple(dot(row, e) for row in g)
        total += weight * F(dot(ge, ge), dot(e, e))
        parallel += weight * F(dot(e, ge), dot(e, e))**2
    return parallel, total - parallel


class SegmentBudget(unittest.TestCase):
    def test_fourth_moments(self):
        for i, j, k, l in product(range(3), repeat=4):
            integral = sum(w * F(e[i]*e[j]*e[k]*e[l], dot(e,e)**2)
                           for e, w in directions())
            expected = F((i == j and k == l) + (i == k and j == l)
                         + (i == l and j == k), 15)
            self.assertEqual(integral, expected)

    def test_divergence_free_fourier_gradients(self):
        count = 0
        for a, k in product(product((-1, 0, 1), repeat=3), repeat=2):
            if not any(a) or not any(k) or dot(a, k):
                continue
            g = [[ai*kj for kj in k] for ai in a]
            z = dot(a,a)*dot(k,k)
            self.assertEqual(split(g), (F(z,15), F(4*z,15)))
            count += 1
        self.assertGreater(count, 100)
        self.assertEqual(F(3,4)*F(2,15), F(1,10))

    def test_trace_free_alone_is_insufficient(self):
        # A local pure rotation has no longitudinal derivative.
        self.assertEqual(split([[0,-1,0],[1,0,0],[0,0,0]]), (0, F(2,3)))
