"""Pairwise pulses in radians, with reversible conditional shifts."""
from math import atan, cos, sin, sqrt, pi, log, fsum
from cmath import exp
from unittest import TestCase


def shift(z):
    return 2*atan(sqrt(3)*sin(z))


def pulse(x, z, n, direction=1):
    return x+direction*shift(z)/n


def seed(x, y, n, a):
    # Invert the strictly increasing cumulative lift.
    l,r = x-1/n,x+1/n
    for _ in range(60):
        mid = (l+r)/2
        if mid+a*sin(n*(mid+y))/n < x:
            l = mid
        else:
            r = mid
    return (l+r)/2


def density(state,n,a):
    x,y,*z = state
    return 1+a*cos(n*(x+y)-sum(map(shift,z)))


class PairTransfer(TestCase):
    def test_omitted(self):
        for d in (3,5,8):
            state = [i*.731 for i in range(d)]
            for i in range(d):
                row = [density(state[:i]+[2*pi*j/512]+state[i+1:],19,.8)
                       for j in range(512)]
                self.assertAlmostEqual(fsum(row)/len(row),1,places=12)

    def test_inverse(self):
        n,a = 19,.8
        z = [.3,.7,1.9,3.6]
        for i in range(128):
            x,y = 2*pi*i/128,.012*i
            b = seed(x,y,n,a)
            c = b
            for u in z:
                c = pulse(c,u,n)
            self.assertAlmostEqual(density([c,y]+z,n,a),density([b,y],n,a))
            for u in reversed(z):
                c = pulse(c,u,n,-1)
            self.assertAlmostEqual(c+a*sin(n*(c+y))/n,x)

    def test_readback(self):
        a,n = .8,19
        data = [(seed(2*pi*i/2048,0,n,a),2*pi*((i*257)%2048)/2048)
                for i in range(2048)]
        # Use product quadrature, not a paired sampling assumption.
        base = sum(exp(1j*n*x) for x,_ in data)/len(data)
        factor = sum(exp(1j*shift(z)) for _,z in data)/len(data)
        self.assertAlmostEqual(abs(base-a/2),0,places=9)
        self.assertAlmostEqual(abs(base*factor),0,places=9)

    def test_entropy(self):
        a,n = .8,19
        expected = 1-sqrt(1-a*a)+log((1+sqrt(1-a*a))/2)
        for rest in ([],[.2],[.2,.9,1.4,2.5]):
            row = [density([2*pi*i/4096,1.3]+rest,n,a) for i in range(4096)]
            self.assertAlmostEqual(fsum(v*log(v) for v in row)/len(row),expected)

    def test_readback_errors(self):
        a,n,eta = .8,19,.3
        # Integrate the recovered moment over two independent phase errors.
        base = [seed(2*pi*i/2048,0,n,a) for i in range(2048)]
        for d in (3,5,9):
            x = sum(exp(1j*n*b) for b in base)/len(base)
            for _ in range(d-2):
                x = (x*exp(1j*eta)+x*exp(-1j*eta))/2
            self.assertAlmostEqual(abs(x),a/2*cos(eta)**(d-2),places=9)

    def test_transient(self):
        # Fundamental pair readout through a continuous partial shear.
        steps = 1024
        values = [sum(exp(1j*s*shift(2*pi*j/steps)) for j in range(steps))/steps
                  for s in (0,.25,.5,.75,1)]
        self.assertAlmostEqual(abs(values[0]),1)
        self.assertAlmostEqual(abs(values[-1]),0)
        self.assertTrue(all(0 < v.real < 1 for v in values[1:-1]))

    def test_one_sample_bit(self):
        a = .8
        row = [cos(2*pi*(i+.5)/65536) for i in range(65536)]
        success = fsum(1+a*abs(v) for v in row)/(2*len(row))
        self.assertAlmostEqual(success,.5+a/pi,places=8)
        for s in (-1,1):
            avg = fsum(v*(1+s*a*v) for v in row)/len(row)
            var = fsum((v-avg)**2*(1+s*a*v) for v in row)/len(row)
            self.assertAlmostEqual(avg,s*a/2)
            self.assertAlmostEqual(var,.5-a*a/4)
