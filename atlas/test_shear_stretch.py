"""Independent Cartesian finite differences for the shear solution."""
from math import cos, exp, pi, sin, sqrt
import unittest


def velocity(nu, t, x, y, z):
    return 0., -x, exp(-nu*(t+t**3/3))*cos(y+t*x)


def stencil(nu, point):
    h = 0.0002
    def offset(j, d):
        p = list(point)
        p[j] += d
        return velocity(nu, *p)
    u = velocity(nu, *point)
    rows = [(offset(j, h), offset(j, -h)) for j in range(4)]
    deriv = [[(a-b)/(2*h) for a,b in zip(p,m)] for p,m in rows]
    lap = [sum(p[i]+m[i]-2*u[i] for p,m in rows[1:])/h**2 for i in range(3)]
    def along(w, i):
        return sum(w[j]*deriv[j+1][i] for j in range(3))
    curl = [deriv[2][2]-deriv[3][1], deriv[3][0]-deriv[1][2], deriv[1][1]-deriv[2][0]]
    residual = [deriv[0][i]+along(u,i)-nu*lap[i] for i in range(3)]
    return residual, sum(curl[i]*along(curl,i) for i in range(3)), sum(v*v for v in curl)/2


class Shear(unittest.TestCase):
    def test_cartesian(self):
        for nu in (0., 0.1, 0.5):
            for t in (0.25, 1., 2.):
                x, y = 0.7, 0.3
                residual, stretch, _ = stencil(nu, (t,x,y,1.))
                self.assertLess(max(map(abs, residual)), 2e-7)
                expected = t*(exp(-nu*(t+t**3/3))*sin(y+t*x))**2
                self.assertAlmostEqual(stretch, expected, places=6)

    def test_transition(self):
        t, h = 1/sqrt(3), 0.0003
        for sign in (-1, 1):
            nu = 3*sqrt(3)/16 + sign*0.001
            def trace(u):
                return stencil(nu, (u,0.7,pi/2-0.7*u,0.))
            self.assertGreater(trace(t)[1], 0)
            self.assertLess(sign*(trace(t+h)[2]-trace(t-h)[2]), 0)
