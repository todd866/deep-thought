import unittest
from fractions import Fraction as F
from math import comb
from atlas.fault_time import phase_moment, observation_laws, ticks


def pattern(moments, h):
    coeff = [1]
    for i in range(len(moments)-1):
        sign = -1 if i < h else 1
        coeff = [a+sign*b for a, b in zip(coeff+[0], [0]+coeff)]
    return sum(c*x for c, x in zip(coeff, moments))/2**(len(moments)-1)


class FaultTime(unittest.TestCase):
    def test_phase(self):
        for k in range(1, 15):
            self.assertEqual(phase_moment(2, k, 1), F(1, 2))
            self.assertEqual(phase_moment(2, k, -1), F(1, 2**k))
            self.assertEqual(phase_moment(3, k, 1), (1+2*F(1, 4)**k)/3)
            self.assertEqual(phase_moment(3, k, -1), 2*F(3, 4)**k/3)

    def test_first_difference(self):
        for d in range(1, 16):
            a, b = observation_laws(d)
            self.assertEqual(a[:2], [1, F(1, 50)])
            self.assertEqual(a[:-1], b[:-1])
            gap = a[-1]-b[-1]
            self.assertLessEqual(abs(gap), F(1, 4**d))
            self.assertGreaterEqual(abs(gap), F(1, 500*4**d))
            m = d+1
            tv = chi = 0
            for h in range(m+1):
                p, q = pattern(a, h), pattern(b, h)
                self.assertGreaterEqual(p, F(4, 5*2**m))
                self.assertGreaterEqual(q, 0)
                self.assertEqual(p-q, (-1)**h*gap/2**m)
                tv += comb(m, h)*abs(p-q)/2
                chi += comb(m, h)*(p-q)**2/p
            self.assertEqual(tv, abs(gap)/2)
            self.assertLessEqual(chi, F(3, 2)*gap**2)
            lower, upper = ticks(d)
            self.assertLess((lower-1)*chi, F(1, 9))
            self.assertGreaterEqual(upper*gap**2, 12)

    def test_bad_order(self):
        for f in (ticks, observation_laws):
            with self.assertRaises(ValueError):
                f(0)
