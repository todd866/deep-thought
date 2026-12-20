"""Check strict edge transitions with integers and phase error with floats."""
from math import pi
from unittest import TestCase

from atlas.test_phase_amplify import A, B, faces, layout
from atlas.test_phase_spectrum import triple


class PhaseBoundaryTest(TestCase):
    def test_tiny_shifts(self):
        for m in (1, 2, 8, 100):
            for scale in (1, 10**9):
                for shift, bits in ((-1, 2*m), (0, m+1), (1, m+1)):
                    y = [0]*m + [34*scale+shift]*m
                    self.assertEqual((faces(y, scale)-1).bit_length(), bits)

    def test_moved_reports(self):
        t = 100*pi/3
        for m in (2, 7, 100):
            for base in (A, B):
                # Units of 1/(400m * 2000). The outer shifts reach 1/800.
                orig = [v*2000 for v in layout(base, m)]
                for shift in (m*10, m*1000):
                    moved = sorted(v+(-1)**i*shift for i, v in enumerate(orig))
                    self.assertEqual(faces(moved, 2000*m), faces(orig, 2000*m))
                    a, b = [[v/(800000*m) for v in y] for y in (orig, moved)]
                    err = sum(abs(u-v) for u, v in zip(a, b))/len(a)
                    z = triple(b, t).real
                    self.assertLessEqual(abs(triple(a, t).real-z), 4*t*err+1e-12)
                    if shift == m*10:
                        self.assertLess(4*t*err+0.004, 1/98)
                        for noise in (-0.004, 0.004):
                            self.assertEqual(z+noise > 27/686, base == A)
