"""Exact examples that attain the relative-error bound on a handoff."""
import unittest
from fractions import Fraction as F
from itertools import pairwise

from atlas.test_slip_lift import plans, THIRD


def midpoint(x, y):
    return tuple((u+v)/2 for u, v in zip(x, y))


def drag(x):
    return sum(u*u+(u+2*v)**2 for u, v in zip(x, x[1:]+x[:1]))


def errors(x):
    return [abs(t-round(t)) for t in (THIRD-u for u in x)]


class Handoff(unittest.TestCase):
    def test_shortcut(self):
        for n in (2, 3, 4, 8, 16):
            vertices = list(plans(n, F(1)))[1:-1]
            contacts = [midpoint(x, y) for x, y in pairwise(vertices)]
            base = drag(vertices[0])
            self.assertTrue(all(drag(x) <= base for x in contacts))
            for x, y in pairwise(contacts):
                e = errors(midpoint(x, y))
                self.assertEqual(sorted(e)[-2:], [F(1, 4)]*2)
                self.assertEqual(sum(e), F(1, 2))
            tied = errors(midpoint(contacts[1], contacts[2]))
            self.assertEqual(max(tied[::2]), max(tied[1::2]))
            self.assertEqual(tied[1:3], [F(1, 4)]*2)

    def test_saturation(self):
        # Two disconnected unit-weight pairs. The first pair carries the
        # two equal peaks. The other pair is silent.
        p = F(1, 4)
        for pin in (F(1, 10), F(1), F(2), F(10)):
            gap = p*pin/(2+pin)
            target, actual = [p, p, 0, 0], [p+gap, p-gap, 0, 0]
            for i in (1, 2, 3):
                self.assertEqual((1+pin)*actual[i], actual[i ^ 1])
            self.assertEqual(max(abs(x-y) for x, y in zip(target, actual)), gap)

    def test_expensive_reset(self):
        vertices = list(plans(4, F(1)))[1:-1]
        self.assertTrue(all(sum(errors(x)) == 0 for x in vertices))
        self.assertGreater(max(map(drag, vertices)), drag(vertices[0])+F(1, 3))
        self.assertTrue(all(sum(a != b for a, b in zip(x, y)) == 1
                            for x, y in pairwise(vertices)))
