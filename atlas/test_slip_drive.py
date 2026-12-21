"""Exact checks on physical coordinates, recomputing the loads from scratch."""
from fractions import Fraction as F
from itertools import pairwise
import unittest

from atlas.test_slip_lift import plans, THIRD


def vertices(n):
    centers = list(plans(n, F(1)))[1:-1]
    yield centers[0]
    for left, right in pairwise(centers):
        # Contract each midpoint toward the common half-turn configuration.
        yield tuple((1-F(1, 2*n))*(x+y)/2-F(1, 12*n)
                    for x, y in zip(left, right))
    yield centers[-1]


class Drive(unittest.TestCase):
    def test_continuous_switch_samples(self):
        for n in (2, 3, 4, 8, 17):
            delta = F(1, 4*n)
            cap = F(1, 4)+(2*n-1)*delta**2
            path = list(vertices(n))
            self.assertEqual(len(path), 2*n+2)
            visited = set()
            for step, (x, y) in enumerate(pairwise(path)):
                for t in (F(0), F(1, 3), F(1, 2), F(1)):
                    z = tuple(u+t*(v-u) for u, v in zip(x, y))
                    h = [abs(THIRD-u-round(THIRD-u)) for u in z]
                    mass = sum(h)
                    drive = [2*u-(mass-u)/(2*n-1) for u in h]
                    self.assertGreaterEqual(min(drive), 0)
                    active = {j for j, f in enumerate(drive) if f}
                    self.assertLessEqual(len(active), 2)
                    if 0 < step < 2*n:
                        self.assertEqual(sum(drive), 1-delta)
                        if 0 < t < 1:
                            self.assertEqual(len(active), 2)
                    if step and not t:
                        self.assertEqual(len(active), 1)
                        visited.update(active)
                        self.assertEqual(sum(u*u for u in h), cap)
                    self.assertLessEqual(sum(u*u for u in h), cap)
                    for a, b in ((0, 1), (1, 4), (1, 1), (299, 100)):
                        drag = sum(a*u*u+b*(u+2*v)**2 for u, v in zip(z, z[1:]+z[:1]))
                        self.assertLessEqual(drag, n*(F(5*a, 9)+b))
            self.assertEqual(visited, set(range(2*n)))
