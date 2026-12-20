"""Exact rational phases for the sparse marker construction."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_clock_orbit import turn, unit


def origin(word, n):
    return sum(4**(16*k+3) for k, b in enumerate(word) if b and 16*k+3 < n)


def phase(word, j):
    return turn(origin(word, j+1), j)


class ClockWordsTest(TestCase):
    def test_exhaustive_words(self):
        for w in product((0, 1), repeat=6):
            for k, b in enumerate(w):
                n = 16*k
                shift = origin(w, n)
                self.assertLessEqual(shift, 4**n)
                for j in range(n, n+16):
                    self.assertEqual(phase(w, j), 4*phase(w, j+1) % 1)
                if b:
                    # Necessary condition for a pass, from slowMode.
                    self.assertGreater(abs(unit(phase(w, n+3))-1), 0.25)
                else:
                    for j in range(n+14):
                        self.assertEqual(phase(w, j), turn(shift, j))
                    self.assertLessEqual(4*F(1, 2**(n+14)), 2*F(1, 2**(n+12)))

    def test_finite_changes_reproduce_a_single_shift(self):
        u = [0, 1, 1, 0]+[1, 0]*4
        v = [1, 0, 0, 1]+[1, 0]*4
        delta = origin(u, 64)-origin(v, 64)
        for j in range(220):
            self.assertEqual(phase(u, j), (turn(delta, j)+phase(v, j)) % 1)

    def test_square_markers_give_consecutive_clear_windows(self):
        for m in range(1, 9):
            last, following = 16*m*m+3, 16*(m+1)**2+3
            w = [int(k in {m*m, (m+1)**2}) for k in range((m+1)**2+1)]
            for n in range(last+1, following-13):
                self.assertEqual(origin(w, n), origin(w, n+14))
            self.assertNotEqual(origin(w, following-13), origin(w, following+1))
            self.assertGreater(abs(unit(phase(w, following))-1), 0.25)
