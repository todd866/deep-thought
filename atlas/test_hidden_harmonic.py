"""Exact finite cyclic cancellation and floating-point trajectory checks."""
from math import atan2, cos, sin, pi, exp, log, cosh, tanh
from cmath import exp as cexp
from fractions import Fraction as Q
from unittest import TestCase


def advance(x, n, gt):
    z = cexp(1j*n*x)
    b = tanh(gt/2)
    delta = -2*atan2(b*z.imag, 1+b*z.real)
    return x+delta/n, abs(1+b*z)**2/(1-b*b)


class HiddenHarmonic(TestCase):
    def test_path(self):
        for n in (3,17,97):
            for gt in (0,1,4,8):
                self.assertAlmostEqual(advance(0,n,gt)[1]/exp(gt),1)
                for i in range(101):
                    x = i/17
                    y,q = advance(x,n,gt)
                    self.assertLessEqual(abs(y-x),pi/n)
                    self.assertLessEqual(q,exp(gt)*(1+1e-11))
                    u,r = advance(y,n,-gt)
                    self.assertAlmostEqual(x,u)
                    self.assertAlmostEqual(q*r,1)

    def test_history(self):
        n = 11
        for gt in (0,1,2,4):
            data = [advance(2*pi*i/(n*1024),n,gt) for i in range(n*1024)]
            for j in (1,2,5,10,n):
                moment = sum(cexp(1j*j*y) for y,_ in data)/len(data)
                self.assertAlmostEqual(abs(moment-(tanh(gt/2) if j==n else 0)),0)
            self.assertAlmostEqual(sum(log(q) for _,q in data)/len(data),2*log(cosh(gt/2)))

    def test_bounded_speed_and_shift(self):
        for g in (1,10,100):
            n = 1000*g
            self.assertLessEqual(Q(g,n),Q(1,1000))
            self.assertLess(pi/n,.004)
            for x in (.01,.32,1.57):
                self.assertLessEqual(abs(g/n*sin(n*x)),.001)

    def test_nonuniform_spectrum(self):
        # P_r(x)+a(P_s(nx)-1) Fourier coefficients, with a below the floor.
        r, a, n = Q(4,5), Q(1,10), 13
        self.assertLess(a,(1-r)/(1+r))
        for s in (Q(1,3),Q(99,100),Q(999999,1000000)):
            def coeff(j):
                return r**j+(a*s**(j//n) if j and j%n==0 else 0)
            self.assertEqual([coeff(j) for j in range(n)],[r**j for j in range(n)])
            self.assertGreater(coeff(n),r**n)

    def test_paired_detection(self):
        for n in (3,11,97):
            for gt in (.05,1.,4.):
                samples = [2*pi*(i+.25)/1024 for i in range(1024)]
                paired = sum(1-cos(advance(x,n,gt)[0]-x) for x in samples)/len(samples)
                self.assertGreaterEqual(paired,2*tanh(gt/2)**2/(pi*n)**2)
                self.assertLessEqual(paired,pi**2/(2*n*n))
