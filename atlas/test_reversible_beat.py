"""Checks in radians. q is the multiplier for the momentum conjugate to phase."""
from cmath import exp
from math import cos, sin, cosh, sinh, sqrt, pi, log, log1p
import unittest


def matrix(delta, gain, t):
    k = gain**2-delta**2
    x = sqrt(abs(k))
    if k == 0:
        u, h = 1, t/2
    elif k > 0:
        u, h = cosh(x*t/2), sinh(x*t/2)/x
    else:
        u, h = cos(x*t/2), sin(x*t/2)/x
    return complex(u,delta*h), gain*h


def flow(z, a, b):
    den = b*z+a.conjugate()
    return (a*z+b)/den, abs(den)**2


class ReversibleBeat(unittest.TestCase):
    def test_all_regimes(self):
        for g in (0, .7, 1, 1.4):
            a,b = matrix(1,g,2)
            self.assertAlmostEqual(abs(a)**2-b*b,1)
            n = 1024
            pairs = [flow(exp(2j*pi*j/n),a,b) for j in range(n)]
            order = sum(z for z,_ in pairs)/n
            self.assertAlmostEqual(abs(order-b/a.conjugate()),0)
            self.assertAlmostEqual(sum(q for _,q in pairs)/n,1+2*b*b)
            self.assertAlmostEqual(sum(log(q) for _,q in pairs)/n,log1p(b*b))
            self.assertAlmostEqual(-log1p(-abs(order)**2),log1p(b*b))
            for i in range(n//2):
                self.assertAlmostEqual(pairs[i][1]+pairs[i+n//2][1],2+4*b*b)

    def test_inverse_and_jacobian(self):
        for g in (.7,1,1.4):
            for x in (.2,1.5,3,4):
                z = exp(1j*x)
                a,b = matrix(1,g,2)
                y,q = flow(z,a,b)
                back,r = flow(y,*matrix(1,g,-2))
                self.assertAlmostEqual(abs(back-z),0)
                self.assertAlmostEqual(q*r,1)
                eps = 1e-6
                diff = flow(z*exp(1j*eps),a,b)[0]-flow(z*exp(-1j*eps),a,b)[0]
                self.assertAlmostEqual(abs(diff)*q/(2*eps),1,places=6)

    def test_false_lock(self):
        delta = log1p(1/510510)
        g = .999*delta
        period = 2*pi/sqrt(delta**2-g**2)
        a,b = matrix(delta,g,period/2)
        self.assertAlmostEqual(abs(b/a),.999)
        self.assertAlmostEqual(1+2*b*b,(1+.999**2)/(1-.999**2))
        for x in (.1,2,4):
            z = exp(1j*x)
            y,q = flow(z,*matrix(delta,g,period))
            self.assertAlmostEqual(abs(y-z),0)
            self.assertAlmostEqual(q,1)

    def test_two_measures(self):
        a,b = matrix(1,1.4,2)
        n = 2048
        grid = [exp(2j*pi*j/n) for j in range(n)]
        density = [1/flow(z,a.conjugate(),-b)[1] for z in grid]
        self.assertAlmostEqual(sum(density)/n,1)
        self.assertAlmostEqual(sum(r*r for r in density)/n,1+2*b*b)
        self.assertAlmostEqual(sum(r*log(r) for r in density)/n,log1p(b*b))

    def test_symplectic_pairing(self):
        k = [1,1,-1,1,-1]
        h = [.25,-.2,.4,1,.6]
        dot = lambda x,y: sum(a*b for a,b in zip(x,y))
        for t in (-2,0,2):
            _,q = flow(exp(.3j),*matrix(1,1.4,t))
            mapped = [x+(1/q-1)*u*dot(k,h)/len(k) for x,u in zip(h,k)]
            self.assertAlmostEqual(dot(mapped,[q*u for u in k]),dot(h,k))
