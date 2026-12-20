"""Exact checks of the half-radius tree, including non-full levels."""
from fractions import Fraction as Q
from random import Random
from unittest import TestCase

from atlas.test_torus_encoding import rational_circle


def encode(phases, a=Q(0)):
    if not phases:
        return [a]
    x, y = phases[0]
    mid = (len(phases) - 1) // 2 + 1
    radius = (1 + a) / 2
    return encode(phases[1:mid], radius*x) + encode(phases[mid:], radius*y)


def squared(u, v):
    return sum((x-y)**2 for x, y in zip(u, v, strict=True))


class Balanced(TestCase):
    def test_two_sided_estimate(self):
        rng = Random(130)
        points = [rational_circle(Q(t, 3)) for t in range(-6, 7)]
        for k in [0, 1, 2, 3, 4, 7, 12, 20, 31, 32, 63, 100, 500, 1000]:
            z, w = (rng.choices(points, k=k) for _ in range(2))
            a, b = encode(z), encode(w)
            self.assertEqual(len(a), k+1)
            self.assertTrue(all(abs(x) <= 1 for x in a+b))
            incoming = sum(squared(x, y) for x, y in zip(z, w, strict=True))
            outgoing = squared(a, b)
            self.assertLessEqual(outgoing, incoming)
            self.assertLessEqual(incoming, 4**k.bit_length() * outgoing)

    def test_worst_case_on_complete_trees(self):
        for depth in range(1, 11):
            rest = [(1, 0)] * (2**depth - 2)
            a = encode([(1, 0)] + rest)
            b = encode([(-1, 0)] + rest)
            self.assertEqual(squared(a, b), Q(4, 4**depth))

    def test_deepest_right_branch(self):
        for k in [2, 5, 20, 500, 1000]:
            rest = [(0, 1)] * (k-1)
            a = encode([(0, 1)] + rest)
            b = encode([(0, -1)] + rest)
            self.assertEqual(a[:-1], b[:-1])
            self.assertEqual(a[-1] - b[-1], Q(2, 2**k.bit_length()))
