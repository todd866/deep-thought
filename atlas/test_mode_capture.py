"""Compare a single fixed spatial kernel with the discrete phase law."""
from cmath import exp
from math import pi, atan
import unittest


class ModeCapture(unittest.TestCase):
    def test_single_kernel(self):
        # Real part of the complex inner product on the unit interval.
        size = 1024
        for rate in (0.1, 0.75, 2.0):
            rho = exp(-rate)
            for n in (0, 1, 7, 24, 100):
                r = 1.75
                y = 0
                for j in range(size):
                    x = (j+0.5)/size
                    z = r*exp(1j*pi*n*x)
                    y += (z/(1-rho*exp(-1j*pi*x))).real/size
                expected = r*exp(-rate*n).real
                self.assertAlmostEqual(y, expected, places=11)
                self.assertAlmostEqual(2*atan((0.5+2*y)/(1+y)),
                                       2*atan((0.5+2*expected)/(1+expected)), places=11)

    def test_sampling_revival(self):
        for size in (5, 16, 101):
            for j in range(size+1):
                a = exp(1j*pi*0.125*j/size)
                b = exp(1j*pi*(0.125+2*size)*j/size)
                self.assertLess(abs(a-b), 1e-12)

    def test_diffusion_equation(self):
        def field(x, t, nu, s, k):
            loss = nu*pi*pi*(k*k*t + k*s*t*t + t**3/3)
            return exp(-loss + 1j*pi*(k+s*t)*x)
        for s, k in ((1, 0), (-1, 2)):
            for x in (0.1, 0.4, 0.95):
                for t in (0.1, 1.2, 1.9):
                    nu, h = 0.03, 0.0001
                    def f(a, b):
                        return field(a, b, nu, s, k)
                    dt = (f(x, t+h)-f(x, t-h))/(2*h)
                    dxx = (f(x+h, t)-2*f(x, t)+f(x-h, t))/(h*h)
                    self.assertLess(abs(dt-1j*pi*s*x*f(x,t)-nu*dxx), 1e-7)

    def test_reversal_and_peak(self):
        for nu in (0.1, 0.001, 0.00001):
            T = (nu*pi*pi)**(-1/3)
            def gradient(t):
                return pi*t*exp(-nu*pi*pi*t**3/3).real
            for ratio in (0.2, 0.9, 1.1, 2):
                self.assertGreater(gradient(T), gradient(T*ratio))
            # Simpson integration of the squared wavenumber on both legs.
            loss = sum(nu*pi*pi*T*(k*k+4*(k+s*T/2)**2+(k+s*T)**2)/6
                       for k, s in [(0, 1), (T, -1)])
            self.assertAlmostEqual(exp(-loss).real, exp(-2/3).real)
