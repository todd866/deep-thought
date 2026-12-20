"""Use exact fractions of a turn to avoid rounding large clock shifts."""
from cmath import exp
from fractions import Fraction as F
from math import pi
from unittest import TestCase


def turn(t, j):
    return (F(t)/(2*4**j)) % 1


def unit(x):
    return exp(2j*pi*float(x % 1))


class ClockOrbitTest(TestCase):
    def test_third_matches_exact_prefix_only(self):
        for n in (0, 1, 7, 40, 150):
            s = F(2*4**n, 3)
            for j in range(n+1):
                self.assertEqual(turn(s, j), F(1, 3))
            self.assertEqual(turn(s, n+1), F(1, 12))
            self.assertEqual(turn(s, n+2), F(1, 48))

    def test_trace_over_both_time_directions(self):
        for n in (1, 5, 12, 21):
            s = F(2*4**n, 3)
            for t in (0, F(-7, 13), F(4**100, 17), -4**50):
                error = sum(2**-j*(unit(turn(t+s, j))-unit(turn(t, j)+F(1, 3)))
                            for j in range(n+24))
                self.assertLessEqual(abs(error), 4*2**-n)

    def test_genuine_shift_unwraps(self):
        s = F(-137, 11)
        for j in range(3, 30):
            principal = (turn(s, j)+F(1, 2)) % 1-F(1, 2)
            self.assertEqual(principal*2*4**j, s)

    def test_single_inconsistent_link(self):
        phases = [F(1, 3)]*12+[F(2, 3)]*4
        broken = [j for j in range(len(phases)-1)
                  if (4*phases[j+1]-phases[j]) % 1]
        self.assertEqual(broken, [11])
