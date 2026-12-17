"""Sphere averages in the exterior pressure argument, using exact moments."""
from fractions import Fraction as F
import unittest
from test_segment_budget import directions, dot


class PressureEscape(unittest.TestCase):
    def test_surface_norm(self):
        # On the unit sphere H=1-3 n_z² and |grad_tan H|²=36 n_z² (1-n_z²).
        mass = angular = 0
        for e, weight in directions():
            z2 = F(e[2]**2, dot(e, e))
            mass += weight*(1-3*z2)**2
            angular += weight*36*z2*(1-z2)
        self.assertEqual(mass, F(4,5))
        self.assertEqual(angular, 6*mass)
        self.assertEqual(mass+angular/9, F(4,3))

    def test_pressure_moment_axes(self):
        # The source pairing with harmonic H_i is twice total squared
        # velocity minus six times the squared component along axis i.
        for diagonal in [(4,4,0), (1,2,3), (2,2,2)]:
            flux = [2*sum(diagonal)-6*x for x in diagonal]
            self.assertEqual(sum(flux), 0)
            if diagonal[2] == 0:
                self.assertEqual(flux[2], 4*F(sum(diagonal),2))
            self.assertEqual(max(map(abs, flux)) == 0, len(set(diagonal)) == 1)
