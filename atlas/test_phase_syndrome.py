"""Check parity recovery for every length-three pattern on three drivers."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_phase_probe import solve


class SyndromeTest(TestCase):
    def test_all_missing_drivers(self):
        orbits = {w: solve(w) for w in product((0, 1), repeat=3)}
        for a, b in product(orbits, repeat=2):
            for message, missing in product((0, 1), range(3)):
                words = [a, b]
                words.insert(missing, tuple(x ^ y ^ message for x, y in zip(a, b)))
                for n in range(3):
                    for errors in product((F(-39, 1000), F(39, 1000)), repeat=3):
                        observed = [orbits[w][3*n]+e >= F(7, 20)
                                    for w, e in zip(words, errors)]
                        self.assertEqual(sum(observed) % 2, message)
