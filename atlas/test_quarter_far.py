"""Exact unit-ball moments for separated axisymmetric vortices, divided by pi."""
from fractions import Fraction as F
from math import factorial
import unittest


class Poly(dict):
    """w = x²+y² and z."""
    def __add__(self, other):
        p = Poly(self)
        for k, a in other.items():
            p[k] = p.get(k, 0) + a
            if not p[k]:
                del p[k]
        return p

    def __rmul__(self, a):
        return Poly({k: a*v for k, v in self.items() if a*v})

    def __sub__(self, other):
        return self + (-1)*other

    def __mul__(self, other):
        p = Poly()
        for (i,j), a in self.items():
            for (k,l), b in other.items():
                t = i+k, j+l
                p[t] = p.get(t, 0) + a*b
        return Poly({k:v for k,v in p.items() if v})

    def dw(self):
        return Poly({(i-1,j):i*a for (i,j),a in self.items() if i})

    def dz(self):
        return Poly({(i,j-1):j*a for (i,j),a in self.items() if j})

    def integral(self):
        # Integral dz dw over 0 <= w <= 1-z². Beta(j/2+1/2,i+2)/(i+1).
        from math import prod
        return sum(v*F(2**(i+2)*factorial(i), prod(range(j+1,j+2*i+4,2)))
                   for (i,j),v in self.items() if j%2 == 0)


one, w, z = (Poly({k:F(1)}) for k in [(0,0),(1,0),(0,1)])
q = w+z*z


def lap5(p):
    return 4*w*p.dw().dw()+8*p.dw()+p.dz().dz()


def solve(source):
    # Peel off q^j H_l by applying Delta^j to each homogeneous remainder.
    result = Poly()
    for n in {2*i+k for i,k in source}:
        rem = Poly({(i,k):a for (i,k),a in source.items() if 2*i+k == n})
        for j in reversed(range(n//2+1)):
            l = n-2*j
            h, power = rem, one
            for t in range(1,j+1):
                h = F(1,2*t*(2*l+2*t+3))*lap5(h)
                power = power*q
            assert not lap5(h)
            rem = rem-power*h
            m = 2*l+2*j+5
            scale = F(1,2*(j+1)*m)
            boundary = scale*(F(m,2*l+3)-1)
            # Radial derivative matches exterior harmonic of degree -l-3.
            assert l*boundary-2*(j+1)*scale == (-l-3)*boundary
            result = result+scale*(F(m,2*l+3)*one-power*q)*h
        assert not rem
    assert lap5(result)+source == {}
    return result


def velocity(psi):
    return (-1)*psi.dz(), 2*(psi+w*psi.dw())


def vort(v):
    h,k = v
    return h.dz()-2*k.dw()


def adv(u, p):
    h,k = u
    return 2*w*h*p.dw()+k*p.dz()


def nonlinear(u,v):
    # Negative cylindrical advection in the (radial/r, vertical) convention.
    return (-1)*(adv(u,v[0])+u[0]*v[0]), (-1)*adv(u,v[1])


def zonal(n):
    # Harmonic extension of z^n/n! from the symmetry axis.
    return Poly({(j,n-2*j):F((-1)**j,4**j*factorial(j)**2*factorial(n-2*j))
                 for j in range(n//2+1)})


def moments(order=2):
    f = (one-q)*(one-q)
    u = velocity(z*f*f)
    h,k = u
    e = vort(u)
    assert (w*e*e*h).integral() == -F(1778384896,75293843625)
    # Gradient of the zonal solid harmonic normalized on axis by z^order/order!
    potential = zonal(order)
    strain = (2*potential.dw(),potential.dz())
    m,n = strain
    assert not vort(strain)
    assert not (2*m+2*w*m.dw()+n.dz())
    assert vort(nonlinear(u,u))+adv(u,e) == {}
    assert vort(nonlinear(u,strain))+vort(nonlinear(strain,u))+adv(strain,e) == {}
    b = velocity(solve((-1)*adv(u,e)))
    v = velocity(solve((-1)*adv(strain,e)))
    assert (w*h*b[0]+k*b[1]).integral() == 0
    source = 2*(w*h*b[0]*(m+2*w*m.dw())+w*(h*b[1]+k*b[0])*m.dz()
                +k*b[1]*n.dz()).integral()
    if order == 2:
        assert source == 3*(k*b[1]).integral()
    response = (w*(2*e*vort(v)*h+e*e*v[0]+6*e*vort(b)*m)).integral()
    return source,response


class FarInteraction(unittest.TestCase):
    def test_two_signs(self):
        self.assertEqual(moments(), (F(3,2)*F(159987531776,106992551791125),
                                     F(2046820352,10756263375)))

    def test_fourth_moments(self):
        s,r = moments(4)
        self.assertEqual((s,r),(F(216392531968,919776306574125),
                                -F(1228590360297472,29422951742559375)))
        s2,r2 = moments(2)
        self.assertEqual((s/s2,r/r2),(F(767431,7316496),-F(36614846,166860925)))

    def test_sixth_and_cutoff(self):
        s2,r2 = moments()
        s6,r6 = moments(6)
        self.assertEqual((s6/s2,r6/r2),(F(117593,95114448),-F(154733,74855235)))
        for order in (8,10):
            self.assertEqual(moments(order),(0,0))

    def test_phase_average(self):
        a, d = (1,-1,1,-1), (1,1,-1,-1)
        def score(x,y):
            # Arbitrary cross weights, unequal rings, side weight > diagonal.
            return sum(11*x[i]*x[(i+1)%4]+3*x[i]*x[(i+2)%4]
                       +7*y[i]*y[(i+1)%4]+2*y[i]*y[(i+2)%4]
                       +sum((i+3*j)**2*x[i]*y[j] for j in range(4))
                       for i in range(4))
        def mean(x,y):
            return F(sum(score(x,y[k:]+y[:k]) for k in range(4)),4)
        self.assertEqual(mean(d,d)-mean(a,a),4*(11-6)+4*(7-4))
        self.assertGreater(mean(d,d),mean(a,d))
        self.assertGreater(mean(d,d),mean(d,a))


if __name__ == '__main__':
    unittest.main()
