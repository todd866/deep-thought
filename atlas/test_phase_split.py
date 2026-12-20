"""Exact integer checks for sharp storage growth and small graph edits."""
from itertools import combinations_with_replacement
from unittest import TestCase

from atlas.test_phase_amplify import faces


class PhaseSplitTest(TestCase):
    def test_sharp(self):
        for m in (1, 2, 3, 10, 500):
            for scale in (m, 10**12*m):
                # Units of 1/(400 scale), delta = 2m units.
                a = [i + (34*scale if i >= m else 0) for i in range(2*m)]
                b = [v - (2*m if i >= m else 0) for i, v in enumerate(a)]
                for y, expected in ((a, 2**(m+1)-1), (b, 2**(2*m))):
                    self.assertEqual(faces(y, scale), expected)
                    ext = y + [68*scale+2*m]
                    self.assertTrue(all(u < v for u, v in zip(ext, ext[1:])))
                    self.assertEqual(faces(ext, scale), expected+1)
                    self.assertEqual(expected.bit_length(), m+1 if y is a else 2*m+1)

    def test_pair_cover(self):
        def widths(y):
            return [sum(b-a < 2 for b in y[i+1:]) for i, a in enumerate(y)]

        grids = [(y, widths(y), faces([17*v for v in y], 1))
                 for y in combinations_with_replacement(range(6), 4)]
        for y, wy, c in grids:
            for z, wz, d in grids:
                if all(abs(a-b) <= 1 for a, b in zip(y, z)):
                    self.assertLessEqual(d, c*(c-1)//2+1)
                if all(b <= a+1 for a, b in zip(wy, wz)):
                    self.assertLessEqual(d, 2*c)
