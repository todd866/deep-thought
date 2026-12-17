"""Constructive checks of the three lower examples, in turns."""
import unittest
from cmath import exp
from math import pi, sin, cos, sqrt, log1p, fsum


def signs(n):
    if n < 1 or n & (n-1):
        raise ValueError('dyadic length required')
    p = q = [1]
    while len(p)<n:
        p,q = p+q,p+[-x for x in q]
    return p


def bump(x):
    return sin(2*pi*x)**3


def primitive(x):
    u = cos(2*pi*x)
    return (2/3-u+u**3/3)/(2*pi)


def sample(pattern, x, t, c=.25):
    n = len(pattern)
    j = int(x*n)
    z = x*n-j
    s = pattern[j%n]
    f = c*s*bump(z)/n
    return 1+t*f, -c*s*primitive(z)/(n*n*(1+t*f))


class CurvatureBand(unittest.TestCase):
    def test_signs(self):
        for n in (1,2,4,8,16,32,64,128):
            a = signs(n)
            for k in range(4*n):
                val = sum(s*exp(-2j*pi*k*l/(4*n)) for l,s in enumerate(a))
                self.assertLessEqual(abs(val),sqrt(2*n)+1e-10)

    def test_entropy(self):
        for n in (2,4,8,16,32):
            grid = [(i+.5)/(n*128) for i in range(n*128)]
            f = [sample(signs(n),x,1)[0]-1 for x in grid]
            self.assertAlmostEqual(fsum(f),0)
            var = fsum(v*v for v in f)/len(f)
            self.assertAlmostEqual(var,5/(16*16*n*n))
            kl = fsum((1+v)*log1p(v) for v in f)/len(f)
            self.assertLessEqual(var/3,kl)
            self.assertLessEqual(kl,var)

    def test_continuity_equation(self):
        for pattern in ([1]*7,signs(16),[1]+[0]*10):
            for j in range(101):
                x = j/101
                h = 1e-6
                def flux(y):
                    rho,v = sample(pattern,y%1,.4)
                    return rho*v
                dt = sample(pattern,x,1)[0]-1
                self.assertAlmostEqual(dt+(flux(x+h)-flux(x-h))/(2*h),0,places=7)

    def test_bands(self):
        n = 16
        for pattern,bound in ((signs(n),.25*sqrt(2)/n**1.5),([1]+[0]*(n-1),.25/n**2),
                              ([1]*n,0)):
            f = [sample(pattern,i/2048,1)[0]-1 for i in range(2048)]
            for k in range(1,n if bound==0 else 2*n+1):
                coefficient = sum(v*exp(-2j*pi*i*k/2048) for i,v in enumerate(f))/2048
                self.assertLessEqual(abs(coefficient),bound+1e-12)
            self.assertAlmostEqual(max(f),.25/n)
