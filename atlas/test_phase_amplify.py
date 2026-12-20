"""Integer coordinates in units of 1/(400m), preserving strictly distinct reports."""
from unittest import TestCase

from atlas.test_phase_nerve import A, B, profiles


def layout(x, m):
    return [4*m*i+j for i in x for j in range(m)]


def faces(y, m):
    return 1+sum(2**sum(v-u < 34*m for v in y[i+1:]) for i, u in enumerate(y))


class PhaseAmplifyTest(TestCase):
    def test_growth(self):
        for m in (1, 2, 3, 7, 20, 100):
            a, b = layout(A, m), layout(B, m)
            self.assertEqual(len(set(a)), 7*m)
            self.assertEqual(len(set(b)), 7*m)
            self.assertEqual(profiles(a), profiles(b))
            l, r = faces(a, m), faces(b, m)
            t = 2**m
            self.assertEqual(l, 3*t**5-2*t**4)
            self.assertEqual(r, t**6+t**4-t**3)
            if m >= 2:
                self.assertEqual((l-1).bit_length(), 5*m+2)
                self.assertEqual((r-1).bit_length(), 6*m+1)
