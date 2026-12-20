"""Exact vertex tests for writing under the maintenance disturbance budget."""
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par


def add(x, d):
    return [a + b for a, b in zip(x, d)]


class NoisyWrite(TestCase):
    def check_vertices(self, c, eps):
        r = c / (1+c)
        self.assertLessEqual(eps, (2-3*r)/4)
        kicks = list(permutations((-eps, F(0), eps)))
        signals = []
        for d, f in product(kicks, repeat=2):
            first = add(e01(c, START), d)
            self.assertLess(max(map(abs, first)), F(1, 2))
            z, x, y = add(e02(c, first), f)
            self.assertEqual(z+x+y, 1)
            self.assertLess(max(abs(x), abs(y)), F(1, 2))
            self.assertTrue(0 < z < 1)
            signals.append(z)
            a = START
            for kick in (d, f):
                a = add(par(c, a), kick)
                self.assertEqual(sum(a), 1)
                self.assertLess(max(map(abs, a)), F(1, 2))
        self.assertEqual(min(signals), r*(1+2*r)/3-(1+r)*eps)
        return min(signals)

    def test_exact_tie_and_success(self):
        c = F(19, 10)
        self.assertEqual(self.check_vertices(c, F(23, 8352)), F(1, 2))
        self.assertGreater(self.check_vertices(c, F(1, 400)), F(1, 2))
        self.assertLess(self.check_vertices(c, F(1, 178)), F(1, 2))

    def test_tuning(self):
        self.assertGreater(self.check_vertices(F(176, 91), F(1, 178)), F(1, 2))
        for n in (180, 200):
            self.assertGreater(self.check_vertices(F(29, 15), F(1, n)), F(1, 2))
        e = F(1, 177)
        self.assertLess(136*e**2 - 178*e + 1, 0)
