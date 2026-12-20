"""Exact witness for a simultaneous half-turn on the left deepest parent."""
from fractions import Fraction as Q
from unittest import TestCase

from atlas.test_balanced_torus import encode, squared


def half_turn(phase):
    x, y = phase
    return (-x, -y)


class RotatingTree(TestCase):
    def test_simultaneous_half_turn_on_parent(self):
        one = (Q(1), Q(0))
        for depth in range(2, 11):
            k = 2**depth - 1
            parent, leaf = depth - 2, depth - 1
            base = [one] * k
            base[parent] = (Q(-1), Q(0))

            low = Q(2, 2**depth)
            high = Q(2) - low

            a = list(base)
            b = list(base)
            a[leaf] = one
            b[leaf] = (Q(-1), Q(0))

            low_sq = squared(encode(a), encode(b))
            self.assertEqual(low_sq, low * low)

            turned = parent
            a[turned] = half_turn(a[turned])
            b[turned] = half_turn(b[turned])
            high_sq = squared(encode(a), encode(b))
            self.assertEqual(high_sq, high * high)

            self.assertEqual(high_sq / low_sq, Q((2**depth - 1) ** 2, 1))

            a[turned] = half_turn(a[turned])
            b[turned] = half_turn(b[turned])
            self.assertEqual(squared(encode(a), encode(b)), low_sq)
