"""Rational two-dimensional output states and exact echo score checks."""
from fractions import Fraction as F
from itertools import product
import unittest


def export(rows, states):
    visibility = 0
    delta = [[0, 0], [0, 0]]
    for (weight, bias), (u, v) in zip(rows, states, strict=True):
        visibility += weight * sum(a*b for a, b in zip(u, v))
        for branch in (1, -1):
            for sign, psi in ((1, u), (-1, v)):
                mass = weight * (1 + sign*branch*bias) / 2
                for i, j in product(range(2), repeat=2):
                    delta[i][j] += branch * mass * psi[i] * psi[j]
    assert delta[0][0] == -delta[1][1]
    return visibility, delta[0][0]**2 + delta[0][1]**2


def pair(s):
    # Rational amplitudes from the half-angle parameter.
    u = ((1-s*s)/(1+s*s), 2*s/(1+s*s))
    return u, u[::-1]


class Export(unittest.TestCase):
    def test_two_readers(self):
        blank = ((1, 0), (1, 0))
        for rows, prefix, partial, full in [
            ([(F(1), F(1, 2))], [], F(43, 45), F(7, 9)),
            ([(F(1, 2), 0), (F(1, 2), 1)], [blank], F(44, 45), F(8, 9))
        ]:
            for states, score, d in [(prefix + [((1, 0), (F(4, 5), F(3, 5)))], partial, F(3, 10)),
                                     (prefix + [pair(F(0))], full, F(1, 2)),
                                     (prefix + [blank], F(1), 0)]:
                v, d2 = export(rows, states)
                self.assertEqual(d2, d*d)
                self.assertEqual((7+2*v)/9, score)

    def test_common_measurement_and_support(self):
        # Slopes 119/120 and 7/24 have rational attaining states.
        rows = [(F(1, 3), 1), (F(2, 3), F(35, 119))]
        price = F(119, 120)
        optimum = F(1, 3)*F(169, 120) + F(2, 3)*F(25, 24)
        vis, d2 = export(rows, [pair(F(1, 5)), pair(F(1, 3))])
        self.assertEqual(price**2*d2, (optimum-vis)**2)
        vectors = [pair(F(k, 10))[0] for k in range(-10, 11, 2)]
        for u, v, a, b in product(vectors[::2], repeat=4):
            vis, d2 = export(rows, [(u, v), (a, b)])
            self.assertLessEqual(price**2*d2, (optimum-vis)**2)

    def test_upper_envelope(self):
        # Square the bound only when its left side is positive.
        choices = [pair(F(k, 10)) for k in (0, 1, 2, 3, 4)]
        for a, b, w in product((F(0), F(1, 4), F(1, 2), F(1)), repeat=3):
            rows = [(w, a), (1-w, b)]
            d = w*a + (1-w)*b
            for states in product(choices, repeat=2):
                vis, d2 = export(rows, states)
                self.assertLessEqual(max(0, vis-1+d)**2 + d2, d*d)
