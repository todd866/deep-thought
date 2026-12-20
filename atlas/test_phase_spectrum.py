"""Numerical cross-checks against the exact spectral identities in Lean."""
from cmath import exp
from math import pi
from unittest import TestCase

from atlas.test_phase_amplify import A, B, layout


def amplitude(y, t):
    return sum(exp(1j*t*x) for x in y)/len(y)


def triple(y, t):
    return amplitude(y, t)**2*amplitude(y, 2*t).conjugate()


class PhaseSpectrumTest(TestCase):
    def test_normalized_contrast(self):
        for m in (1, 2, 7, 100):
            a, b = [[i/(400*m) for i in layout(x, m)] for x in (A, B)]
            t = 100*pi/3
            for u in (0, -1, 12.9, t, 2*t, 1000*pi):
                self.assertAlmostEqual(abs(amplitude(a, u)), abs(amplitude(b, u)), places=12)
            self.assertGreater(abs(triple(a, t)-triple(b, t)), 1/343)
            for y in (a, b):
                self.assertLess(abs(triple([v+0.875 for v in y], t)-triple(y, t)), 1e-12)
            # A different frequency can fail to distinguish them.
            self.assertLess(abs(triple(a, 50*pi)-triple(b, 50*pi)), 1e-12)

    def test_one_bit_budget(self):
        for m in (2, 3, 10, 100, 1000):
            for base, expected in ((A, 5*m+2), (B, 6*m+1)):
                y = [i/(400*m) for i in layout(base, m)]
                value = triple(y, 100*pi/3).real
                for error in (-0.999/98, 0, 0.999/98):
                    bit = value + error > 27/686
                    self.assertEqual(5*m+2 if bit else 6*m+1, expected)
