"""Reconstruct time slices from the coordinates and check topology by matrix rank."""
from collections import Counter
from math import floor, pi, sin
from unittest import TestCase

from atlas.test_phase_cube import masks
from atlas.test_phase_local import coordinates
from atlas.test_phase_join import reduced_betti


def frame(q, word, t):
    amplitude = sin(pi*t)**2 if t != floor(t) else 0
    return [tuple(v/2 if v >= 0 else -amplitude for v in row)
            for row in coordinates(q, word(floor(t)))]


class PhaseWordFlowTest(TestCase):
    def test_profiles_and_hidden_word(self):
        w = lambda n: n in {-2, 1, 2}
        for q in range(3):
            for t in (-1.5, -0.5, 0, 0.125, 0.5, 1.125, 1.5, 2.5):
                y, z = frame(q, lambda _: False, t), frame(q, w, t)
                self.assertEqual(len(set(z)), len(z))
                for d in (0.5, 0.55, 0.75, 1, 1.1):
                    a, b = masks(y, d), masks(z, d)
                    for i in range(len(z)):
                        self.assertEqual(Counter(len(s) for s in a if i in s),
                                         Counter(len(s) for s in b if i in s))
                    if d == 0.75:
                        bit = not w(floor(t)) and sin(pi*t)**2 >= 0.5
                        self.assertEqual(reduced_betti(b, q+1), int(bit))

    def test_seams(self):
        for n in range(-2, 3):
            y = frame(1, lambda _: False, n)
            self.assertEqual(y, frame(1, lambda _: True, n))
            for step in (-1e-6, 1e-6):
                z = frame(1, lambda k: k % 2, n+step)
                self.assertLess(max(abs((a-b)/step) for r, s in zip(z, y)
                                    for a, b in zip(r, s)), 1e-5)
