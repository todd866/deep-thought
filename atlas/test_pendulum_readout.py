"""Check curvature using a centred difference of the observed position."""
from math import cos, pi, sin, sqrt
import unittest


def second(a, v, b, k):
    h = 0.0005
    accel = -sin(a) + k*sin(b-a)
    def position(t):
        return cos(a+v*t+accel*t*t/2)
    return (position(h)-2*position(0)+position(-h))/h**2


class Pendulum(unittest.TestCase):
    def test_indistinguishable_rest_states(self):
        a, k = pi/4, 1.25
        self.assertEqual((cos(a), 0), (cos(-a), 0))
        gap = second(a, 0, a, k) - second(a, 0, -a, k)
        self.assertAlmostEqual(gap, -k/sqrt(2), places=6)

    def test_joint_reflection_and_blind_cases(self):
        for a, b, k in [(0.4, 0.7, 0), (0, 0.7, 1), (pi/2, 0.7, 1), (0.4, 0, 1)]:
            self.assertAlmostEqual(second(a, 0.3, b, k), second(a, 0.3, -b, k), places=6)
        self.assertEqual(second(0.4, 0.3, 0.7, 1), second(-0.4, -0.3, -0.7, 1))
