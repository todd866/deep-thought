"""Exact controls for stationary marginals and bounded feedback."""
from fractions import Fraction as Q
from unittest import TestCase


def f(x):
    return 1-x*x


def level(x):
    return abs(1-x-x*x)


def drift(x):
    return level(x)*x*(1-x)


class StationaryCapture(TestCase):
    def test_drift(self):
        for i in range(201):
            x = Q(i,200)
            self.assertEqual(level(f(x))-level(x),drift(x))
            self.assertGreaterEqual(drift(x),0)

    def test_nearly_exact_cycles(self):
        for n in range(2,9):
            a = Q(1,10**n)
            b = f(a)
            eps = abs(a-f(b))
            self.assertTrue(0 < eps < Q(3,80))
            self.assertTrue(0 < drift(a)+drift(b) <= 6*eps)

    def test_arbitrary_stationary_permutation(self):
        for n in range(2,26):
            grid = [Q(i,n) for i in range(n+1)]
            for k in range(n+1):
                target = grid[k:]+grid[:k]
                error = sum(abs(y-f(x)) for x,y in zip(grid,target))
                self.assertLessEqual(sum(map(drift,grid)),3*error)
                trap = lambda x: x<=Q(1,4) or x>=Q(9,10)
                entries = sum(not trap(x) and trap(y) for x,y in zip(grid,target))
                exits = sum(trap(x) and not trap(y) for x,y in zip(grid,target))
                self.assertEqual(entries,exits)
