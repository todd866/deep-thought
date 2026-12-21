"""Analytic driven-qubit checks: H=X, off-diagonal dephase R=2, Bloch start +Z."""
import unittest
from math import cos, exp, pi, sin, sqrt


S3 = sqrt(3)
G = 2


def bloch_z(t, R=2):
    if R == 0:
        return cos(2 * t)
    return exp(-t) * (cos(S3 * t) + sin(S3 * t) / S3)


def bloch_zp(t, R=2):
    if R == 0:
        return -2 * sin(2 * t)
    c, s = cos(S3 * t), sin(S3 * t)
    z = exp(-t) * (c + s / S3)
    return -z + exp(-t) * (-S3 * s + c)


def purity(t, R=2):
    z = bloch_z(t, R)
    if R == 0:
        return 1.0
    y = bloch_zp(t, R) / 2
    return (1 + y * y + z * z) / 2


def extrema(n):
    return [k * pi / S3 for k in range(n + 1)]


class ClockRepeat(unittest.TestCase):
    def test_analytic_ode(self):
        for t in (0.0, 0.17, 0.9, 2.4):
            z, zp, zpp = bloch_z(t), bloch_zp(t), bloch_zp(t + 1e-5) - bloch_zp(t - 1e-5)
            zpp /= 2e-5
            self.assertAlmostEqual(zpp + 2 * zp + 4 * z, 0, places=8)
        self.assertAlmostEqual(bloch_z(0), 1)
        self.assertAlmostEqual(bloch_zp(0), 0)

    def test_extrema_budget(self):
        for n in range(1, 8):
            zs = [bloch_z(t) for t in extrema(n)]
            V = sum(abs(zs[i + 1] - zs[i]) for i in range(n))
            tN, zN = extrema(n)[-1], zs[-1]
            P = (1 + zN * zN) / 2
            self.assertLessEqual(G * V * V, 4 * tN * (1 - P) + 1e-12)

    def test_resolved_ticks(self):
        delta = (1 + exp(-pi / S3)) * exp(-7 * pi / S3)
        for n in range(2, 8):
            zs = [bloch_z(t) for t in extrema(n)]
            V = sum(abs(zs[i + 1] - zs[i]) for i in range(n))
            self.assertLessEqual(n * delta, V + 1e-15)

    def test_zero_return_blindness(self):
        for k in range(1, 6):
            t = (k - 1 / 3) * pi / S3
            self.assertAlmostEqual(bloch_z(t), 0, places=12)
            y = bloch_zp(t) / 2
            self.assertGreater(abs(y), 1e-6)
            self.assertAlmostEqual(purity(t), (1 + y * y) / 2)
            end = t + pi / S3
            peak = k * pi / S3
            travel = abs(bloch_z(peak)-bloch_z(t)) + abs(bloch_z(end)-bloch_z(peak))
            self.assertAlmostEqual(bloch_z(end)-bloch_z(t), 0)
            self.assertGreater(travel, 0)
            self.assertLessEqual(G*travel**2, 4*(end-t)*(purity(t)-purity(end)) + 1e-14)

    def test_no_dephase_bypass(self):
        zs = [bloch_z(k * pi / 4, 0) for k in range(3)]
        V = sum(abs(zs[i + 1] - zs[i]) for i in range(2))
        T = pi / 2
        self.assertAlmostEqual(purity(T, 0), 1)
        self.assertAlmostEqual(1 - purity(T, 0), 0)
        self.assertGreater(V, 0.5)
        self.assertGreater(G * V * V, 4 * T * (1 - purity(T, 0)))


if __name__ == "__main__":
    unittest.main()