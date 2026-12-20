"""Forward real sampling and an explicit control for missing half steps."""
from math import pi
from unittest import TestCase
from atlas.test_sparse_ear import hear


class RealReadTest(TestCase):
    def test_real_whole_steps_miss_fastest_sine(self):
        x, y = [1j, 0.5], [-1j, 0.5]
        for s in [0, 1, 4, 16, 64, 256]:
            self.assertAlmostEqual(hear(x, s).real, hear(y, s).real)
        self.assertAlmostEqual(hear(y, 0.5).real - hear(x, 0.5).real, 2)

    def test_recover_finite_with_unknown_offset(self):
        x = [0.3+1j, -0.7j, 0.1-0.1j, 0.2+0.1j, -0.03]
        bias = 21.25
        obs = [hear(x, 2**k/2).real + bias for k in range(2*len(x)+2)]
        baseline = obs[-1]
        y = [0j]*len(x)
        for k in reversed(range(len(x))):
            t = 4**k
            full = obs[2*k+1] - baseline - (hear(y, t)-hear(y, 0)).real
            half = obs[2*k] - baseline - (hear(y, t/2)-hear(y, 0)).real
            y[k] = complex(-full/2, (full-2*half)/2)
        for a, b in zip(x, y):
            self.assertAlmostEqual(a, b)
        self.assertAlmostEqual(baseline-hear(y, 0).real, bias)

    def test_first_difference_needs_larger_bound(self):
        x = [0j, 1j]
        self.assertGreater(abs((hear(x, 1)-hear(x, 0)).real), pi**2/60)
