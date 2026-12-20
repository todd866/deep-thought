"""Finite controls for the topology proof. Angles are fractions of a turn."""
from fractions import Fraction as F
from unittest import TestCase

from atlas.test_clock_orbit import turn
from atlas.test_clock_words import origin, phase


class ClockPathsTest(TestCase):
    def test_shift_between_arbitrary_finite_words(self):
        u, v = [1, 0, 0, 1], [0, 1, 1, 0]
        for depth in (0, 3, 19, 27, 40, 55):
            shift = origin(v, depth+1)-origin(u, depth+1)
            for j in range(depth+1):
                self.assertEqual((phase(u, j)+turn(shift, j)) % 1, phase(v, j))

    def test_reversing_clock_preserves_links(self):
        for n in range(17):
            t = F(n, 16)
            s = 125*t*(1-t)*(2*t-1)
            for j in range(12):
                self.assertEqual(turn(s, j), (4*turn(s, j+1)) % 1)

    def test_naive_path_breaks_relation(self):
        # Both constant banks have linked endpoints, but straight angle
        # interpolation from zero to one third passes through a broken link.
        for fraction in (0, F(1, 2), 1):
            x = fraction*F(1, 3)
            self.assertEqual(x == (4*x) % 1, fraction in (0, 1))

    def test_one_full_turn_in_slowest_visible_mode(self):
        for n in (1, 5, 60):
            shift = 2*4**n
            self.assertTrue(all(turn(shift, j) == 0 for j in range(n+1)))
            self.assertEqual(turn(shift, n+1), F(1, 4))
