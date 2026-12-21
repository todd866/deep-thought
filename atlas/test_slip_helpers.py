"""Measure deviations at an actual half-turn on the contracted path."""
from fractions import Fraction as F
from itertools import pairwise
import unittest

from atlas.test_slip_lift import plans, THIRD


def crossing(n, a, b):
    base = n*(F(5*a, 9)+b)
    toll = 2*(b-a*THIRD)
    for x, y in pairwise(plans(n, base/(base+toll))):
        if x[1] > -F(1, 6) >= y[1]:
            t = (x[1]+F(1, 6))/(x[1]-y[1])
            z = [u+t*(v-u) for u, v in zip(x, y)]
            drag = sum(a*u*u+b*(u+2*v)**2 for u, v in zip(z, z[1:]+z[:1]))
            deviations = [abs(u-round(u)) for u in (THIRD-v for v in z)]
            tie = deviations.pop(1)
            return drag-base, tie, deviations
    raise AssertionError("No crossing")


class Helpers(unittest.TestCase):
    def test_bounds(self):
        for n in (2, 3, 8, 32, 128):
            for a, b in ((1, 100), (1, 4), (99, 300)):
                extra, tie, d = crossing(n, a, b)
                self.assertLessEqual(extra, 0)
                self.assertEqual(tie, F(1, 2))
                c = F(b-3*a, 48*b)
                squared = sum(x*x for x in d)
                self.assertGreaterEqual(sum(d), c)
                self.assertGreaterEqual(sum(x > 0 for x in d)*squared, c*c)
                self.assertGreaterEqual(sum(d)**2/squared, c*c/squared)
                self.assertLessEqual(squared, (2*(b-a*THIRD))**2/(a*(F(5*a, 9)+b)*n))

    def test_closed_form(self):
        for n in (2, 8, 32, 128):
            _, _, d = crossing(n, 1, 4)
            self.assertEqual(sum(d), F(66*(n-1), 41*n+66))
            self.assertEqual(sum(x*x for x in d), F(484*(5*n-7), (41*n+66)**2))
