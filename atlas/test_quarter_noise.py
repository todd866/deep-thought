"""Closed loops with indistinguishable Frobenius-bounded samples."""
from itertools import product
from math import ceil, cos, dist, pi, sin, sqrt
import unittest


def wheel(r, t):
    x = (1 + 2*r*cos(t))/3
    y = (1 - r*cos(t) + sqrt(3)*r*sin(t))/3
    z = 1 - x - y
    return (x, y, z, z, x, y, y, z, x)


def block(delta, orientation):
    """Lifted angles, with one critical gap and smaller approach/return steps."""
    limit = pi - 2*delta
    n = ceil(delta/limit) + 1
    m = ceil(pi/limit) + 1
    start = [delta*i/n for i in range(n+1)] if delta else [0]
    half = start + [pi-a for a in reversed(start)]
    return ([orientation*t for t in half] +
            [orientation*pi + pi*i/m for i in range(1, m+1)])


class NoisyWinding(unittest.TestCase):
    def test_common_record(self):
        for delta, r in product((0, pi/6, pi/3, .49*pi), (.05, .5)):
            limit = pi - 2*delta
            eps = sqrt(2)*r*sin(delta)
            paths = [block(delta, s) for s in (-1, 1)]
            for path in paths:
                steps = [abs(b-a) for a, b in zip(path, path[1:])]
                self.assertAlmostEqual(max(steps), limit)
                self.assertEqual(sum(abs(s-limit) < 1e-10 for s in steps), 1)
                self.assertLess(dist(wheel(r, path[-1]), wheel(r, 0)), 1e-12)
            errors = []
            for a, b in zip(*paths, strict=True):
                p, q = wheel(r, a), wheel(r, b)
                self.assertGreaterEqual(min(p+q), -1e-12)
                observed = [(x+y)/2 for x, y in zip(p, q)]
                errors.extend((dist(p, observed), dist(q, observed)))
            self.assertAlmostEqual(max(errors), eps)
            windings = {round(sum(p[-1] for p in seq)/(2*pi))
                        for seq in product(paths, repeat=5)}
            self.assertEqual(windings, set(range(6)))

    def test_single_long_gap(self):
        for k, delta in product(range(13), (0, pi/8, .47*pi)):
            n = 1 + ceil(k*pi/(pi-2*delta))
            reference = [wheel(.5, 0)] + [
                wheel(.5, -k*pi + i*k*pi/n) for i in range(n+1)]
            self.assertLess(dist(reference[0], reference[-1]), 1e-12)
            compatible = []
            for w in range(-2, k+3):
                angles = [0] + [(2*w-k)*pi + i*k*pi/n for i in range(n+1)]
                for sample, angle in zip(reference, angles, strict=True):
                    self.assertLess(dist(sample, wheel(.5, angle)), 1e-12)
                self.assertAlmostEqual(angles[-1], 2*pi*w)
                steps = [abs(b-a) for a, b in zip(angles, angles[1:])]
                self.assertLess(max(steps[1:])+2*delta, pi)
                if steps[0]+2*delta < (k+1)*pi:
                    compatible.append(w)
            self.assertEqual(compatible, list(range(k+1)))
            for offset in (-13, 0, 23):
                residues = {(w+offset) % (k+1) for w in compatible}
                self.assertEqual(len(residues), k+1)
