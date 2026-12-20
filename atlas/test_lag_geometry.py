"""Exact integer checks for irregular detector positions."""
from itertools import combinations, combinations_with_replacement, product
from unittest import TestCase


def width(grid, error):
    # A finite grid contains the domain endpoints. An interval can be
    # expanded to grid endpoints without changing its interior samples.
    return max(b-a for a, b in combinations(grid, 2)
               if all(y-x <= 4*error for x,y in combinations(grid,2)
                      if a < x and y < b))


def bracket(grid, obs, k, error):
    lo, hi = grid[0], grid[-1]
    for a,b in combinations(grid,2):
        if b-a > 4*error:
            if 2*(obs[a]-obs[b]) >= (2*k+1)*(b-a):
                lo = max(lo,a)
            else:
                hi = min(hi,b)
    return lo, hi


class TestGeometry(TestCase):
    def test_two_probes(self):
        for a,b in combinations(range(1,12),2):
            for error in range(4):
                self.assertEqual(width([0,a,b,12],error),
                                 12 if b-a <= 4*error else max(b,12-a))

    def test_uniform(self):
        for n in range(1,12):
            for d in range(1,9):
                for e in range(8):
                    self.assertEqual(width(list(range(0,n*d+1,d)),e),
                                     min(n, 2+4*e//d)*d)

    def test_constructive(self):
        grid = [0, 3, 9, 11, 20]
        for e in (0,1,2):
            diameter = width(grid,e)
            for values in combinations_with_replacement(range(0,21,4),3):
                clean = [sum(max(0,x-t) for x in values) for t in grid]
                for signs in product((-1,1),repeat=len(grid)):
                    obs = {t:y+e*z for t,y,z in zip(grid,clean,signs)}
                    for k,x in enumerate(reversed(values)):
                        lo,hi = bracket(grid,obs,k,e)
                        self.assertTrue(lo <= x <= hi)
                        self.assertLessEqual(hi-lo,diameter)
