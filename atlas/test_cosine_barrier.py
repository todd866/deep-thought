"""Numerical path checks for smooth nonlinear and sharp coordinate sensors."""
from math import cos, sin, pi
from unittest import TestCase


def walk(n, t):
    def phase(x):
        if x <= 0:
            return 1j
        if x >= 1:
            return -1j
        return complex(sin(pi*x), cos(pi*x))
    return [phase(t-i) for i in range(n)]


def collision(n, sensor):
    def diff(t):
        u = walk(n, t)
        return sensor(u) - sensor([z.conjugate() for z in u])
    a, b = 0., float(n)
    assert diff(a) == -diff(b)
    for _ in range(65):
        mid = (a+b)/2
        if diff(mid) == 0:
            return walk(n, mid)
        if diff(a)*diff(mid) <= 0:
            b = mid
        else:
            a = mid
    return walk(n, (a+b)/2)


class CosineBarrier(TestCase):
    def test_nonlinear(self):
        for n in (2, 5, 20, 128):
            def sensor(z):
                return sum((i+1)*x.imag*(1+z[i-1].real**2) for i, x in enumerate(z))/n
            u = collision(n, sensor)
            v = [z.conjugate() for z in u]
            self.assertAlmostEqual(sensor(u), sensor(v), places=9)
            self.assertEqual([x.real for x in u], [x.real for x in v])
            self.assertGreaterEqual(sum(x == -y for x, y in zip(u, v)), n-1)

    def test_coordinate_bound(self):
        for n in (1, 2, 5, 32):
            u = collision(n, lambda z: z[0].imag)
            self.assertAlmostEqual(u[0].imag, 0)
            self.assertEqual(sum(x == -x.conjugate() for x in u), n-1)
