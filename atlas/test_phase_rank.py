"""Exact chord pairs for a family of mixed, rank-deficient readings."""
from fractions import Fraction as F
from unittest import TestCase


class PhaseRankTest(TestCase):
    def test_one_missing_direction(self):
        for n in range(1, 9):
            # First pair antipodal. Remaining pairs have rational chord lengths.
            u, v = [F(1), F(0)], [F(-1), F(0)]
            for j in range(1, n):
                r, s = F(2*j, 1+j*j), F(1-j*j, 1+j*j)
                u.extend((r, s))
                v.extend((-r, s))
            for x in (u, v):
                for i in range(0, 2*n, 2):
                    self.assertEqual(x[i]**2+x[i+1]**2, 1)
            # Rows independent by their identity minor on columns 1 through 2n-1.
            def read(x):
                return [x[i]-(u[i]-v[i])*x[0]/2 for i in range(1, 2*n)]
            self.assertEqual(read(u), read(v))
            self.assertEqual(u[0]-v[0], 2)
            self.assertNotEqual((read(u), u[0]), (read(v), v[0]))
