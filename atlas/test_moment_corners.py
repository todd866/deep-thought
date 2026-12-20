"""Exact corner verification for moment cubes with a constant geometric tail."""
from fractions import Fraction as Q
from itertools import product
import unittest

from atlas.test_echo_moments import inverse

BASE = Q(1, 25)


def poly(n):
    coeffs = [Q(1)]
    for i in range(n):
        r = BASE**i
        coeffs = [r * a - b for a, b in zip(coeffs + [Q(0)], [Q(0)] + coeffs)]
    return coeffs


def tail_scale(d):
    n = d - 1
    return BASE ** (n * (n + 1) // 2) / (1 - BASE**d)


def radius(d):
    n = d - 1
    denom = Q(1)
    for i in range(n):
        denom *= 1 + BASE**i
    return tail_scale(d) / denom


def tail_moment(n, m):
    step = BASE ** (m + 1)
    return (step**n) / (1 - step)


def solve(target, rows=None, p=None, tails=None, scale=None):
    d = len(target)
    n = d - 1
    p = poly(n) if p is None else p
    scale = tail_scale(d) if scale is None else scale
    tails = [tail_moment(n, m) for m in range(d)] if tails is None else tails
    rows = list(inverse(n)) if rows is None else rows
    t = sum(a * y for a, y in zip(p, target)) / scale
    rem = [target[m] - t * tails[m] for m in range(n)]
    head = [sum(a * y for a, y in zip(row, rem)) for row in rows]
    return head, t


def moments(head, t, d, tails=None):
    n = len(head)
    tails = [tail_moment(n, m) for m in range(d)] if tails is None else tails
    return [
        sum(c * BASE ** (j * (m + 1)) for j, c in enumerate(head)) + t * tails[m]
        for m in range(d)
    ]


class MomentCornersTest(unittest.TestCase):
    def test_corners(self):
        for d in range(1, 9):
            n = d - 1
            r = radius(d)
            p = poly(n)
            scale = tail_scale(d)
            tails = [tail_moment(n, m) for m in range(d)]
            rows = list(inverse(n))
            for signs in product((-1, 1), repeat=d):
                target = [s * r for s in signs]
                head, t = solve(target, rows=rows, p=p, tails=tails, scale=scale)
                self.assertEqual(len(head), n)
                self.assertLessEqual(abs(t), 1)
                for c in head:
                    self.assertLessEqual(abs(c), Q(2, 23))
                    self.assertLessEqual(abs(c), 1)
                self.assertEqual(moments(head, t, d, tails=tails), target)

    def test_linear_certificate(self):
        # Columns give the amplitudes for radius-scaled coordinate vectors.
        # Each absolute row sum is the exact worst case on the unit cube.
        for d in range(1, 26):
            n = d - 1
            r = radius(d)
            p, rows = poly(n), list(inverse(n))
            tails = [tail_moment(n, m) for m in range(d)]
            columns = []
            for j in range(d):
                y = [r if i == j else Q(0) for i in range(d)]
                head, t = solve(y, rows, p, tails)
                self.assertEqual(moments(head, t, d, tails), y)
                columns.append(head + [t])
            norms = [sum(map(abs, row)) for row in zip(*columns)]
            self.assertEqual(norms[-1], 1)
            self.assertTrue(all(v <= Q(2, 23) for v in norms[:-1]))
            self.assertLessEqual(max(norms), 1)
