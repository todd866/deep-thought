import math
import unittest
from fractions import Fraction


def wave(a, z, w):
    return [z*math.cos(n*a) + w*math.sin(n*a) for n in range(16)]


def fit(x):
    u, v, s, t = x[:4]
    den = 2*(v*v + s*s)
    return (v*(u+s) + s*(v+t))/den if den else 0


def run(c, u, v):
    out = [u, v]
    for _ in range(14):
        out.append(2*c*out[-1] - out[-2])
    return out


class UnknownStep(unittest.TestCase):
    def test_replay(self):
        for i in range(513):
            a = i*math.pi/256
            for z, w in [(0, 0), (1, 0), (0, 1), (-2, 3)]:
                x = wave(a, z, w)
                for y, target in zip(run(fit(x), *x[:2]), x):
                    self.assertAlmostEqual(y, target, delta=1e-10)
                self.assertEqual(x, wave(-a, z, -w))

    def test_three_fail(self):
        for c in (0, Fraction(1, 2)):
            self.assertEqual(run(c, 1, 0)[:4], [1, 0, -1, -2*c])

    def test_near_extremal(self):
        for n in (4, 100, 10**6):
            c, d = 1-Fraction(1, n), 1-Fraction(2, n)
            v = (1+d)/(c-d)
            u = (2*c+1)*v
            x, y = run(c, u, v), run(d, u-1, v+1)
            r = [a-b for a, b in zip(x, y)]
            self.assertEqual(r[:4], [1, -1, 1, -1])
            self.assertEqual(r[4], -15+Fraction(24, n)-Fraction(8, n*n))
            self.assertEqual((fit(x), fit(y)), (c, d))
            self.assertLess(abs(r[4]), 15)


if __name__ == '__main__':
    unittest.main()
