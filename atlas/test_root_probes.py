"""Root-only opposite phases stay separated under shared midpoint-driven rotations."""
from fractions import Fraction as Q
from unittest import TestCase

from atlas.test_balanced_torus import encode, squared
from atlas.test_torus_encoding import rational_circle


def phase_sq(z, w):
    return (z[0] - w[0]) ** 2 + (z[1] - w[1]) ** 2


def input_sq(z, w):
    return sum(phase_sq(a, b) for a, b in zip(z, w, strict=True))


def mul(u, z):
    ux, uy = u
    zx, zy = z
    return (ux * zx - uy * zy, ux * zy + uy * zx)


def midpoint(vec_a, vec_b):
    return [(x + y) / 2 for x, y in zip(vec_a, vec_b, strict=True)]


def perturb_toward_first(first, mid, other):
    step = [(a - m) / 10 for a, m in zip(first, mid, strict=True)]
    probe = [m + t for m, t in zip(mid, step, strict=True)]
    return squared(probe, other)


class RootProbes(TestCase):
    def test_shared_rotations_from_midpoint(self):
        one = (Q(1), Q(0))
        neg = (Q(-1), Q(0))
        for depth in range(1, 8):
            k = 2**depth - 1
            z = [one] * k
            w = list(z)
            w[0] = neg
            prev_mid = midpoint(encode(z), encode(w))
            for _ in range(6):
                # Quantise the feedback only, keeping exact rational error checks.
                rots = [rational_circle(Q(1 + int(8 * prev_mid[i]), 5)) for i in range(k)]
                z = [mul(rots[i], zi) for i, zi in enumerate(z)]
                w = [mul(rots[i], wi) for i, wi in enumerate(w)]
                ea, eb = encode(z), encode(w)
                prev_mid = midpoint(ea, eb)
                want_out = Q(4, 4**depth)
                budget = Q(1, 4**depth)
                self.assertEqual(input_sq(z, w), Q(4))
                self.assertEqual(squared(ea, eb), want_out)
                self.assertEqual(squared(ea, prev_mid), budget)
                self.assertEqual(squared(eb, prev_mid), budget)
                self.assertGreater(perturb_toward_first(ea, prev_mid, eb), budget)
