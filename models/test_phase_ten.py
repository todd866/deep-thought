"""Verify both sides of the ten-tick error bound."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_ten import A, B, C, PAIRS, bound, collision, decode, schedule
else:
    from phase_ten import A, B, C, PAIRS, bound, collision, decode, schedule


def run(p, rule, x, noise, offset=0):
    out = []
    for pulse, e in zip(schedule(p), noise, strict=True):
        a, b, c, d = x
        x = (b, c, d, a+b+c*rule[2]+d*rule[3]+pulse)
        out.append((x[-1]+e+offset)%1)
    return tuple(out)


class TenTests(unittest.TestCase):
    def test_coefficients(self):
        for sign, (left, u, right, v) in zip((1, -1, -1), PAIRS):
            for rule, w in ((left, u), (right, v)):
                weights = tuple(a+sign*b for a, b in zip((*w, 0), (0, *w)))
                self.assertEqual(bound(rule, weights, 1, 0), 16)
                self.assertLessEqual(bound(rule, w, 1, 0), 18)

    def test_collision(self):
        for p in (F(1, 18), F(1, 10), F(4, 39)):
            y, cases = collision(p)
            self.assertTrue({A, B} <= decode(y, 3*p/16, p))
            for case in cases:
                self.assertEqual(max(map(abs, case[2])), 3*p/16)
                self.assertEqual(run(p, *case), y)

    def test_adversarial_corners(self):
        p, eta = F(4, 39), F(1, 54)
        for rule in (A, B, C):
            for signs in product((-1, 1), repeat=10):
                err = [eta*s for s in signs]
                y = run(p, rule, (F(1, 7), 0, 0, F(3, 5)), err, F(5, 17))
                self.assertEqual(decode(y, eta, p), {rule})
