"""Numerical controls for sensitivity relative to the lost reading."""
from math import pi
from unittest import TestCase

from atlas.test_erasure import impulse, ends
from atlas.test_sparse_ear import hear


class RepairBudgetTest(TestCase):
    def test_select_each_time_separately(self):
        probes = [j/128 for j in range(129)]
        maxima = []
        for m in range(16):
            x, b = impulse(m)
            maxima.append(max(abs(hear(x, t).real+b) for t in probes))
            self.assertAlmostEqual(hear(x, 2**m/2).real+b, 1)
        self.assertLessEqual(sum(maxima), 20*4*pi/3)
        self.assertAlmostEqual(maxima[0], 1)
        self.assertLess(maxima[12], 0.000004)

    def test_realised_gain(self):
        for m in (0, 3, 6, 9, 12):
            x, b = impulse(m)
            scale = 1/(1+sum(abs(v)*2**j for j, v in enumerate(x)))
            pairs = [ends(scale*v*2**j) for j, v in enumerate(x)]
            left, right = ([p[i]*2**-j for j, p in enumerate(pairs)] for i in (0, 1))
            for t in (0, 0.25, 0.375, 1, 2**m/2):
                observed = (hear(left, t)-hear(right, t)).real + scale*b
                self.assertAlmostEqual(observed/scale, hear(x, t).real+b)
