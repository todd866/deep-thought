from fractions import Fraction
from math import comb
from unittest import TestCase

from models.square_dwell import SCALE, axis, bands, certify, correct


class DwellTest(TestCase):
    def test_envelope(self):
        for n in (1, 7, 32, 101):
            bounds = axis(n, Fraction(-1), Fraction(1))
            for i in range(50, 71):
                p = Fraction(i, 100)
                for k, w in enumerate(bounds):
                    self.assertLessEqual(Fraction(w, SCALE),
                                         comb(n,k)*p**k*(1-p)**(n-k))

    def test_annulus(self):
        for n in (7, 30, 100):
            first = list(range(n+1))
            second = first[::-1]
            expected = sum(k*(n-l) for k in first for l in first
                           if (34*n)**2 <= (1000*k-600*n)**2 +
                           (1000*l-600*n)**2 <= (86*n)**2)
            self.assertEqual(correct(bands(n), first, second, True), expected)
            self.assertEqual(correct(bands(n), first, second, False),
                             sum(first)*sum(second)-expected)

    def test_all_phases(self):
        self.assertEqual([v*10000//1 for v in certify()], [9156, 7791, 7955])
