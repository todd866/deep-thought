"""Compute every edge explicitly, including a symmetry-breaking probe."""
from itertools import product
from math import cos, sin
import unittest


def read(signs, probe=False):
    k, x, v = 0.13, 0.47, -0.22
    q = [s*x for bit in signs for s in (bit, bit, -bit, -bit)]
    record, degrees = [], []
    for i, a in enumerate(q):
        force = -sin(a)
        degree = 0
        for j, b in enumerate(q):
            if i == j:
                continue
            weight = k + (1+i//2 if i//2 == j//2 else 0)
            if probe and {i, j} == {0, 4}:
                weight += 0.25
            degree += weight
            force += weight*sin(b-a)
        record.append((cos(a), -sin(a)*(a/x)*v, -cos(a)*v*v-sin(a)*force))
        degrees.append(round(degree, 10))
    return record, degrees


class Balanced(unittest.TestCase):
    def test_distinct_twin_weights(self):
        for n in range(1, 6):
            reference, degrees = read([1]*n)
            self.assertEqual(len(set(degrees)), 2*n)
            for signs in product((-1, 1), repeat=n):
                record, _ = read(signs)
                for obs, base in zip(record, reference):
                    for value, expected in zip(obs, base):
                        self.assertAlmostEqual(value, expected, places=12)

    def test_one_probe_reveals_relative_bit(self):
        same = read([1, 1], True)[0][0]
        opposite = read([1, -1], True)[0][0]
        self.assertEqual(same[:2], opposite[:2])
        self.assertAlmostEqual(same[2]-opposite[2], -0.25*sin(0.47)*sin(0.94))
