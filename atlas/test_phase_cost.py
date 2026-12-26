import unittest
from fractions import Fraction as F
from math import sqrt, isqrt
from atlas.phase_cost import feasible, minimum, overlap, plan


class PhaseCost(unittest.TestCase):
    def test_all_integer_allocations(self):
        # Dynamic programming over every possible allocation of m weight units.
        size = 80
        reward = [isqrt(j)+(sqrt(j)-isqrt(j))**2 for j in range(size+1)]
        dp = [0.]*(size+1)
        for r in range(1, size+1):
            dp = [max(dp[m-j]+reward[j] for j in range(m+1)) for m in range(size+1)]
            for m in range(r, size+1):
                self.assertAlmostEqual(dp[m]/m, overlap(m,r), places=12)
                for eps in (F(1,10), F(1,4), F(1,2)):
                    self.assertEqual(feasible(m, r, eps), dp[m]/m+1e-12 >= 1-eps)

    def test_realisation(self):
        for m in range(1, 33):
            for r in range(1,m+1):
                q = [[0.]*m for _ in range(m)]
                start = 0
                for k,e in plan(m,r):
                    masses = [1.]*k+([sqrt(k*k+e)-k] if e else [])
                    for i,x in enumerate(masses):
                        for j,y in enumerate(masses):
                            q[start+i][start+j] = x*y/m
                    start += len(masses)
                self.assertAlmostEqual(sum(map(sum,q)), 1)
                tv = sum(abs(q[i][j]-(i==j)/m) for i in range(m) for j in range(m))/2
                self.assertAlmostEqual(1-tv, overlap(m,r))

    def test_minimum(self):
        for m in (1,5,24,1024,2**100):
            for e in (F(0), F(1,10), F(1,2), F(9,10)):
                r = minimum(m,e)
                self.assertTrue(feasible(m,r,e))
                if r > 1:
                    self.assertFalse(feasible(m,r-1,e))
                self.assertGreaterEqual(r, m*(1-e)**2)
