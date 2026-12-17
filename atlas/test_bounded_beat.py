from math import cos, sin, pi, sqrt
from unittest import TestCase
from atlas.test_reversible_beat import flow, matrix


class BoundedBeat(TestCase):
    def test_extrema(self):
        for g in (0, .25, .75, .999):
            peak = pi/sqrt(1-g*g)
            a,b = matrix(1,g,peak)
            radius = (1+g)/(1-g)
            for z,q0 in ((-1j,radius), (1j,1/radius)):
                y,q = flow(z,a,b)
                self.assertAlmostEqual(abs(y+z),0)
                self.assertAlmostEqual(q/q0,1)
                self.assertAlmostEqual(q*(1-g*y.imag),1-g*z.imag)

    def test_energy_and_momentum(self):
        # k=(1,-1), orthogonal speed (1,1), delta=1. Unit initial ball.
        for g in (.25,.75,.999):
            M = (1+g)/(1-g)
            V = 3
            for i in range(17):
                z = complex(cos(i),sin(i))
                P, U = sin(i)/sqrt(2),cos(i)/sqrt(2)
                H = 2*U+P*(1-g*z.imag)+V*(M+1)
                self.assertGreaterEqual(H,0)
                for j in range(-8,9):
                    a,b = matrix(1,g,j*pi/(4*sqrt(1-g*g)))
                    y,q = flow(z,a,b)
                    r = sqrt(2*(U*U+(q*P)**2))
                    self.assertLessEqual(r,M+1e-10)
                    value = 2*U+q*P*(1-g*y.imag)+V*max(r-M,0)**3+V*(M+1)
                    self.assertAlmostEqual(value,H)

    def test_finite_horizon(self):
        for g in (.75,1,1.5):
            for t in (0,.5,2,4):
                a,b = matrix(1,g,t)
                R = abs(b/a)
                qmax = (1+R)/(1-R)
                self.assertAlmostEqual(qmax,(abs(a)+abs(b))**2)
                z = a.conjugate()/abs(a)
                self.assertAlmostEqual(flow(z,a,b)[1],qmax)

    def test_strictly_convex(self):
        from math import exp
        # Normalised parallel momentum u = k·p/sqrt(d).
        d, T, eps = 3, 2., .001
        dt = T/2000
        for g in (.75,1,1.4):
            for x in (-1., .3, 1.8):
                a, u = x, 1.
                for _ in range(2000):
                    mid = a+dt/2*(1-g*sin(a)+sqrt(d)*eps*u)
                    mom = u+dt/2*g*cos(a)*u
                    a += dt*(1-g*sin(mid)+sqrt(d)*eps*mom)
                    u += dt*g*cos(mid)*mom
                target,_ = flow(complex(cos(x),sin(x)),*matrix(1,g,T))
                self.assertLessEqual(abs(complex(cos(a),sin(a))-target),
                                     sqrt(d)*eps*T*exp(g*T))
