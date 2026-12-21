"""Exhaustive two-sample separations from the physical displacements."""
import unittest
from itertools import combinations
from fractions import Fraction as F
from atlas.test_slip_rotor import view


class RotorDelay(unittest.TestCase):
    def test_every_lag_and_phase_pair(self):
        for n in (*range(2, 13), 20, 31):
            period = 4*n+2
            orbit = [view(n, p) for p in range(period)]
            scaled = [4*n*(sum(x[::2])-sum(x[1::2])) for x in orbit]
            self.assertTrue(all(y.denominator == 1 for y in scaled))
            c = list(map(int, scaled))
            for d in range(period):
                samples = zip(c, c[d:]+c[:d])
                separation = min(max(abs(x-u), abs(y-v))
                                 for (x, y), (u, v) in combinations(samples, 2))
                if d in (0, period//2):
                    self.assertEqual(separation, 0)
                    self.assertNotEqual(orbit[2], orbit[0])
                    for k in range(period):
                        self.assertEqual(orbit[(1+d*k) % period], orbit[(d*k-1) % period])
                else:
                    self.assertEqual(F(separation, 4*n), 1-F(1, 2*n))
