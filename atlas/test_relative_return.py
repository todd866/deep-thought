"""Independent numerical checks of coherent readout after two lifted loops."""
from cmath import exp
from math import sqrt, tau
from unittest import TestCase


def lift(u):
    r = 1/sqrt(2)
    x = (1, 0)
    for y in [(r,r), (0,1), (r*u,r), (1,0)]:
        dot = sum(a.conjugate()*b for a,b in zip(x,y))
        x = tuple(b*dot.conjugate()/abs(dot) for b in y)
    return x[0]


def measure(u,v):
    return abs(u+v)**2, abs(u-1j*v)**2


class RelativeReturn(TestCase):
    def test_independent_lifts(self):
        phases = [exp(1j*tau*k/32) for k in range(32)]
        for u in phases:
            for v in phases:
                a,b = lift(u),lift(v)
                p,q = measure(a,b)
                z = complex(p-2,q-2)/2
                self.assertAlmostEqual(z,u.conjugate()*v)
                g = exp(0.73j)
                s,t = measure(g*a,g*b)
                self.assertAlmostEqual(p,s)
                self.assertAlmostEqual(q,t)

    def test_lost_coherence(self):
        for v in (1,1j,-1,-1j):
            shots = [measure(1,v*g) for g in (1,1j,-1,-1j)]
            for channel in zip(*shots):
                self.assertAlmostEqual(sum(channel)/4,2)
