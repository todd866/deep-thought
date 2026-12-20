"""Evaluate the actual five observations on a rational boundary grid."""
from fractions import Fraction as F
from unittest import TestCase


def responses(x, y):
    a = b = 0
    for v in (x, y, -x, -y, 0):
        a, b = a*F(1, 2)+v, b*F(3, 4)+v
    return a, b


class TestWidth(TestCase):
    def test_boundary(self):
        separations, errors = [], []
        for j in range(-60, 61):
            for s in (-1, 1):
                for x, y in [(F(j, 60), F(s)), (F(s), F(j, 60))]:
                    a, b = responses(x, y)
                    self.assertEqual(responses(-x, -y), (-a, -b))
                    self.assertEqual(F(32, 3)*a-F(256, 21)*b, x)
                    self.assertEqual(-8*a+F(128, 21)*b, y)
                    u = y+F(37, 60)*x
                    c, d = responses(0, u)
                    errors.append(max(abs(a-c), abs(b-d)))
                    separations.append(2*max(abs(a), abs(b)))
        self.assertEqual(min(separations), F(7, 80))
        self.assertEqual(max(errors), F(7, 160))
        self.assertEqual(2*max(errors), min(separations))
