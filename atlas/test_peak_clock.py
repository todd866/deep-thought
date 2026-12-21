"""Fixed-peak X drive, dephasing g>0: y'=-uz-gy, z'=uy; |u|≤U."""
import random
import unittest
from math import cos, exp, pi, sin, sqrt

K = 6


def yz(t, y, z, u, g):
    if u == 0:
        return y * exp(-g * t), z
    if g == 0:
        c, s = cos(u * t), sin(u * t)
        return y * c - z * s, y * s + z * c
    if 4 * u * u == g * g:
        decay = exp(-g*t/2)
        return (decay*(y+t*(-u*z-g*y/2)), decay*(z+t*(u*y+g*z/2)))
    if 4 * u * u < g * g:
        sq = sqrt(g * g - 4 * u * u)
        l1, l2 = (-g + sq) / 2, (-g - sq) / 2
        v1, v2 = -(l1 + g) / u, -(l2 + g) / u
        c2 = (z - v1 * y) / (v2 - v1)
        e1, e2 = exp(l1 * t), exp(l2 * t)
        return (y - c2) * e1 + c2 * e2, (y - c2) * v1 * e1 + c2 * v2 * e2
    w = sqrt(4 * u * u - g * g) / 2
    e = exp(-g * t / 2)
    b, d = (-u * z - g * y / 2) / w, (u * y + g * z / 2) / w
    ct, st = cos(w * t), sin(w * t)
    return e * (y * ct + b * st), e * (z * ct + d * st)


def cap(g, U, y0, z0, y1, z1):
    loss = y0 * y0 + z0 * z0 - y1 * y1 - z1 * z1
    return abs(z1 - z0) ** 3 <= K * (2 + U / (2 * g)) * loss + 1e-9


class PeakClock(unittest.TestCase):
    def test_analytic_ode(self):
        for g, u in ((1.7, 0.4), (0.3, 2.1), (2.0, 2.0), (2.0, 1.0)):
            y, z, h = 0.2, 0.95, 1e-4
            y1, z1 = yz(h, y, z, u, g)
            self.assertAlmostEqual(y1, y + h * (-u * z - g * y), places=5)
            self.assertAlmostEqual(z1, z + h * u * y, places=5)
            self.assertAlmostEqual(y1 * y1 + z1 * z1 - y * y - z * z, -2 * g * y * y * h, places=4)
            self.assertLessEqual(y * y + z * z, 1)
        y1, z1 = yz(2, 0.3, 0.9, 0, 1.1)
        self.assertAlmostEqual(z1, 0.9)
        self.assertAlmostEqual(y1, 0.3 * exp(-2.2), places=6)

    def test_cubic_budget(self):
        rng = random.Random(1)
        for _ in range(120):
            g, U = rng.uniform(0.1, 4), rng.uniform(0.5, 8)
            y, z, pts = 0.0, 1.0, [(0.0, 1.0)]
            for _ in range(rng.randint(1, 5)):
                y, z = yz(rng.uniform(0, 2), y, z, rng.uniform(-U, U), g)
                pts.append((y, z))
            for i in range(len(pts)):
                for j in range(i + 1, len(pts)):
                    self.assertTrue(cap(g, U, *pts[i], *pts[j]))
            for k in range(len(pts) - 1):
                self.assertTrue(cap(g, U, *pts[k], *pts[k + 1]))
            loss = pts[0][0] ** 2 + pts[0][1] ** 2 - pts[-1][0] ** 2 - pts[-1][1] ** 2
            tot = sum(abs(pts[k + 1][1] - pts[k][1]) ** 3 for k in range(len(pts) - 1))
            self.assertLessEqual(tot, K * (2 + U / (2 * g)) * loss + 1e-9)

    def test_pole_pause_and_bypass(self):
        g, U = 2.0, pi
        y, z = 0.03, sqrt(1 - 9e-4)
        z0 = z
        y, z = yz(15, y, z, 0, g)
        self.assertAlmostEqual(z, z0, places=3)
        self.assertLess(abs(y), 0.03)
        for w in (0.2, 0.5):
            y, z = 0.0, 1.0
            for s in range(32):
                y, z = yz(w / 32, y, z, U * sin(pi * (s + 0.5) / 32), g)
            self.assertLess(y * y + z * z, 1.0)
            self.assertTrue(cap(g, U, 0.0, 1.0, y, z))
        # A perfect pole remains unchanged even over a long wait.
        self.assertEqual(yz(1e6, 0., -1., 0., g), (0., -1.))
        # Using a positive gap in the bound for a zero-gap evolution fails.
        self.assertFalse(cap(1.0, 1.0, 0.0, 1.0, *yz(pi / 2, 0, 1, 1, 0)))


if __name__ == "__main__":
    unittest.main()
