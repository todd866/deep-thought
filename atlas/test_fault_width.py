import unittest
from fractions import Fraction as F
from math import asin, pi, cos, sin, exp, comb
from atlas.fault_width import families, score
from atlas.test_fault_time import pattern


class Width(unittest.TestCase):
    def test_same_pair(self):
        for d in range(1, 13):
            m = d+1
            for a, b in families(d, m):
                self.assertEqual(a[:2], [1, F(1, 50)])
                self.assertEqual(a[:m], b[:m])
                self.assertGreaterEqual(abs(a[m]-b[m]), F(1, 2000*4**d))

    def test_projection(self):
        for d in range(1, 6):
            for h in (d+1, d+4, 3*d+1):
                tail = F(sum(comb(h, j) for j in range(h+1)
                             if abs(2*j-h) > d), 2**h)
                for a, b in families(d, h):
                    tv = sum(comb(h, j)*abs(pattern(a, j)-pattern(b, j))
                             for j in range(h+1))/2
                    self.assertLessEqual(tv**2, 4*tail)

    def test_capped_score(self):
        for m in (2, 3, 7, 21):
            h = 32*m
            t = asin(2*pi*m/h)
            w = exp(-h/2)
            for z in (0., .25, .7, 1.):
                u = complex(cos(t), z*sin(t))
                term = total = complex(w)
                for j in range(1, h+1):
                    term *= h*u/(2*j)
                    total += term
                ideal = exp(-h*(1-cos(t))/2)*cos(pi*m*z)
                self.assertLessEqual(abs(total.real-ideal), exp(-h/6)+1e-12)
                if z == 1.:
                    self.assertAlmostEqual(score([1]*h, m), total.real)
            self.assertLess(2*exp(-h/6), .001*exp(-20*m*m/h))
        self.assertLessEqual(abs(score([1, -1]*1000, 10)), 1.)

    def test_width_guard(self):
        with self.assertRaises(ValueError):
            score([1]*63, 2)
