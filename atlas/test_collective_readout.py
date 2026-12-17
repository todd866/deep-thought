"""Compare the reduced state against forces summed over the full weighted graph."""
from itertools import product
from math import cos, sin, pi
import unittest


class Collective(unittest.TestCase):
    def test_unequal_angles_and_speeds(self):
        k = 0.071
        angles = [0., pi/2, -0.75, 1.04, pi]
        speeds = [1.13, -0.35, 0.89, 1.22, -1.4]
        gain = 1 + 4*k*sum(map(cos, angles))
        for signs in product((-1, 1), repeat=len(angles)):
            labels = [(i, s) for i, bit in enumerate(signs)
                      for s in (bit, bit, -bit, -bit)]
            for j, (i, s) in enumerate(labels):
                a, v = s*angles[i], s*speeds[i]
                acc = -sin(a)
                for l, (m, r) in enumerate(labels):
                    weight = k + (1+j//2 if j//2 == l//2 else 0)
                    acc += weight*sin(r*angles[m]-a)
                x, y = cos(a), -sin(a)*v
                w = -x*v*v - sin(a)*acc
                self.assertAlmostEqual(acc, -gain*sin(a), places=12)
                self.assertAlmostEqual(w, gain*(1-x*x)-x*speeds[i]**2, places=12)
                self.assertAlmostEqual(y*y+x*(gain*(1-x*x)-w), speeds[i]**2, places=12)

    def test_split_twin_breaks_reduction(self):
        # With one twin displaced, its extra link weight changes the response.
        a, displacement = 0.47, 0.02
        def curvature(extra):
            q = (a, a+displacement, -a, -a)
            acc = -sin(a) + 0.1*sum(sin(b-a) for b in q)
            acc += extra*sin(q[1]-a)
            return -sin(a)*acc
        self.assertAlmostEqual(curvature(1)-curvature(2), sin(a)*sin(displacement))
        self.assertGreater(abs(curvature(1)-curvature(2)), 0.009)
