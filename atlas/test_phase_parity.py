from fractions import Fraction
from itertools import product
from math import cos, pi, fsum
import unittest
from atlas.phase_parity import cap, density, gate, product_correlation, threshold_sign


class PhaseParity(unittest.TestCase):
    def test_threshold_separation(self):
        self.assertEqual(threshold_sign(Fraction(21, 100)), 1)
        self.assertEqual(threshold_sign(Fraction(1, 10)), -1)
        for n in (3, 4, 8, 25, 1000):
            self.assertLessEqual(cap(n), .58)
            self.assertGreater(product_correlation(n), .81)

    def test_integral(self):
        for n in (3, 5, 12):
            m = 32768
            v = fsum(abs(gate(2*pi*(i+.5)/m, 1/(10*n))) for i in range(m))/m
            self.assertAlmostEqual(.9*v**n, product_correlation(n), places=5)

    def test_uniform_projections(self):
        grid = [2*pi*(i+.5)/8 for i in range(8)]
        for x, y in product(grid, repeat=2):
            row = [density((x, y, z)) for z in grid]
            self.assertAlmostEqual(fsum(row)/len(row), 1)
            self.assertTrue(all(.1 < r < 1.9 for r in row))
            for z,r in zip(grid,row):
                self.assertAlmostEqual(density((-x,-y,-z)), r)

    def test_locked_triple(self):
        # Midpoint quadrature for the uniform slice x+y+z=0.
        m = 256
        def sign(t):
            return 1 if cos(t) >= 0 else -1
        xs = [2*pi*(i+.25)/m for i in range(m)]
        r = sum(sign(x)*sign(y)*sign(-x-y) for x,y in product(xs,repeat=2))/m**2
        self.assertAlmostEqual(r, .5, delta=.01)
