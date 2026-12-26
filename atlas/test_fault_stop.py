import unittest
from fractions import Fraction as F
from math import comb
from atlas.fault_order import pattern
from atlas.fault_stop import path, schedule, vote


class Stop(unittest.TestCase):
    def test_approach(self):
        for d in (1, 2, 3, 6, 12, 20):
            a = path(d, 0)
            self.assertEqual(a[0], (F(9, 10), 0))
            previous = 1
            for r in (1, 10, 100):
                b = path(d, r)
                self.assertTrue(all(w > 0 and 0 < z < 1 for w, z in b))
                self.assertEqual(sum(w for w, z in b), 1)
                self.assertEqual(sum(w*z for w, z in b), F(1, 50))
                for k in range(d+2):
                    self.assertEqual(sum(w*z**k for w, z in a)==sum(w*z**k for w, z in b),
                                     k <= d)
                n = d+1
                tv = sum(comb(n, h)*abs(pattern(a, n, h)-pattern(b, n, h))
                         for h in range(n+1))/2
                self.assertTrue(0 < tv < previous)
                previous = tv

    def test_schedule(self):
        for risk in (F(1, 3), F(1, 100)):
            total = 0
            for j in range(1, 101):
                count, threshold = schedule(j, risk)
                total += F(j*j, count)
                if j > 1:
                    self.assertFalse(vote(j, int(threshold*count), risk))
                    self.assertTrue(vote(j, int(threshold*count)+1, risk))
            self.assertLess(total, risk)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            schedule(0)
        with self.assertRaises(ValueError):
            path(0, 1)
        with self.assertRaises(ValueError):
            vote(1, 7)
