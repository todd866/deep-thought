"""Direct threshold sweeps, with all endpoint errors on a small grid."""
from itertools import product
from unittest import TestCase


class ThresholdSweep(TestCase):
    def test_noisy_decode(self):
        # Units of 1/100. Include ties, zeros, permutations and sign changes.
        grid = (0, 25, 50, 75, 100)
        for xs in product((-100, -50, 0, 25, 75), repeat=4):
            w = [y for x in xs for y in (-x, 0, x)] + [0]*6
            clean = [sum(max(y-t, 0) for y in w) for t in grid]
            truth = sorted(map(abs, xs), reverse=True)
            for errors in product((-1, 1), repeat=len(grid)):
                sums = [min(k*t+y+e for t, y, e in zip(grid, clean, errors))
                        for k in range(len(xs)+1)]
                for k, value in enumerate(sums):
                    self.assertLessEqual(abs(value-sum(truth[:k])), 1)
                for k, x in enumerate(truth):
                    self.assertLessEqual(abs(sums[k+1]-sums[k]-x), 2)
