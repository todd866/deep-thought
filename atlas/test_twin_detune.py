"""Check critical scaling against independent log-coordinate quadrature."""
from math import atan, cos, exp, log, pi, sin, sinh, sqrt
import unittest


def turn(delta, mu):
    # x=tan((π-a)/2)=exp(z) on the incoming half, doubled.
    start = log(delta)/2 - 30
    step = (30-start)/8000
    total = 0.
    for i in range(8000):
        z = 2*(start+(i+.5)*step)
        total += 4/sqrt(delta*exp(-z)+2*delta+(4+delta)*exp(z)+4*mu)
    return total*step


def profile(m):
    h = pi/4096
    def integrand(t):
        c, s = cos(t)**2, sin(t)**2
        return 4/sqrt(c*c+4*s*s+4*m*s*c)
    return h*sum(integrand((i+.5)*h) for i in range(2048))


class Detune(unittest.TestCase):
    def test_crossover(self):
        for m in (-.9, -.25, 0, 1, 3):
            d = 1e-16
            self.assertAlmostEqual(turn(d, m*sqrt(d))*d**.25, profile(m), places=5)

    def test_log_coefficient(self):
        for mu in (1, .5, .1, .01):
            diff = turn(1e-18, mu)-turn(1e-12, mu)
            self.assertAlmostEqual(diff*sqrt(mu), log(1e6), places=5)

    def test_barrier(self):
        for k in (.51, .75, 1.):
            c = -1/(2*k)
            barrier = (2*k-1)**2/(2*k)
            self.assertAlmostEqual((1+c)**2+(1-2*k)*(1-c*c), -barrier)

    def test_orbit(self):
        for r in (1., .5, .1):
            def a(t):
                return 2*atan(sinh(r*t)/r)
            for t in (.3, 2., 5.):
                h = .0002
                acc = (a(t+h)-2*a(t)+a(t-h))/h**2
                self.assertAlmostEqual(acc, -sin(a(t))-(1-r*r)/2*sin(2*a(t)), places=6)
