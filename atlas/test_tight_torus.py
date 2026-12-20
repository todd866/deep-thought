"""Numerical cross-check of the actual balanced encoder and the lower-bound witness."""
from math import cos, sin, sqrt
from unittest import TestCase
from atlas.test_balanced_torus import encode, squared


def packed(z):
    if len(z) == 1:
        return z
    mid = len(z)//2
    return [(sqrt(0.5), sqrt(0.5))] + packed(z[:mid]) + packed(z[mid:])


def gain(h):
    a = 0
    for _ in range(h):
        a = (1+a)/(2*sqrt(2))
    return (1+a)/2


class TightTorus(TestCase):
    def test_chord_geometry(self):
        for h in range(7):
            n = 2**h
            z = [(cos(i), sin(i)) for i in range(n)]
            w = [(cos(i*i+1), sin(i*i+1)) for i in range(n)]
            a, b = encode(packed(z)), encode(packed(w))
            self.assertEqual(len(a), 2*n)
            self.assertAlmostEqual(squared(a, b), gain(h)**2 * sum(map(squared, z, w)), places=10)

    def test_quarter_turn_witness(self):
        for h in range(5):
            n = 2**h
            z = [(1., 0.)]*n
            origin = encode(packed(z))
            vectors = []
            for j in range(n):
                for sign in [-1., 1.]:
                    y = encode(packed(z[:j]+[(0., sign)]+z[j+1:]))
                    v = [b-a for a, b in zip(origin, y)]
                    self.assertAlmostEqual(sum(a*a for a in v), 2*gain(h)**2)
                    for u in vectors:
                        self.assertAlmostEqual(sum(a*b for a, b in zip(u, v)), 0)
                    vectors.append(v)
