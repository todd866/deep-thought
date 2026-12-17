"""Discrete checks of pair geometry, without a fluid evolution model."""
from itertools import permutations, product
from math import sin, sqrt
import unittest
from test_angle_budget import dot, cross, unit


def norm(x):
    return sqrt(dot(x, x))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def pair(e, u, v):
    a, b, c = dot(e, u), dot(e, v), dot(e, cross(u, v))
    return a*c, abs(a-b)/(abs(a)+abs(b)) if a or b else 0


class TestPairDepletion(unittest.TestCase):
    def test_same_and_opposite(self):
        u, e = (1, 1, 0), (1, 0, 0)
        for sign, expected in ((1, 0), (-1, 1)):
            v = (sign, 0, 1)
            self.assertEqual(pair(e, u, v), (1, expected))
            self.assertEqual(pair(sub((0, 0, 0), e), v, u), (-sign, expected))
        self.assertEqual(pair(e, (0, 1, 0), (0, 0, 1)), (0, 0))

    def test_solenoidal_samples(self):
        points = list(product((0.2, 1.0, 3.7), repeat=3))
        field = {x: (sin(x[1]), sin(x[2]), sin(x[0])) for x in points}
        total = old = new = paired = 0
        means = {x: [0., 0., 0.] for x in points}
        for x, y in permutations(points, 2):
            u, v = field[x], field[y]
            r = norm(sub(x, y))
            value, theta = pair(unit(sub(x, y)), u, v)
            reverse, theta2 = pair(unit(sub(y, x)), v, u)
            self.assertEqual(theta, theta2)
            self.assertAlmostEqual(abs(value+reverse), theta*(abs(value)+abs(reverse)))
            total += value/r**3
            paired += abs(value+reverse)/(2*r**3)
            old += abs(value)/r**3
            new += theta*abs(value)/r**3
            h = abs(value)/(norm(u)**2 * norm(v) * sqrt(r))
            self.assertLessEqual(theta*h, (norm(sub(u,v))/norm(u))**2/sqrt(r)+1e-12)
            weight = norm(v)/r**2.5
            means[x][0] += weight
            means[x][1] += weight*h
            means[x][2] += weight*h*theta
        def W(i):
            return sum(dot(field[x], field[x])*(m[i]/m[0])**2 for x,m in means.items())
        self.assertLess(abs(total), paired)
        self.assertAlmostEqual(paired, new)
        self.assertLess(new, old)
        self.assertLess(W(2), W(1))
