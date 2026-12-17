"""Direct quadrature of transported fields, independent of the Lean equalities."""
from cmath import exp
from math import cos, pi, sin
import unittest


def cardinal(nodes, j, carrier):
    a = nodes[j]
    coeff = [a**(-carrier)]
    for i,b in enumerate(nodes):
        if i == j:
            continue
        out = [0j]*(len(coeff)+1)
        for p,c in enumerate(coeff):
            out[p] -= b*c/(a-b)
            out[p+1] += c/(a-b)
        coeff = out
    return coeff


def band(w):
    return max(0,1-w*w)**4


def sample(coeff, carrier, x, t, steps=4096):
    out = 0j
    for i in range(steps):
        y = pi*((i+0.5)/steps-0.5)
        v, dv = pi*sin(y), pi*cos(y)
        for p,c in enumerate(coeff):
            k = carrier+p
            out += c*k*dv*band(k*v)*exp(1j*k*(x-t*v))
    return out/(2*steps)


class FluidProbe(unittest.TestCase):
    def test_three_continuous_probes(self):
        points = [-1.3,0.42,2.25]
        nodes = [exp(1j*x) for x in points]
        for j,carrier in enumerate([1,4,9]):
            coeff = cardinal(nodes,j,carrier)
            for t in (-1.31,0,0.89):
                inverse = sum(band(w)*exp(-1j*t*w)
                              for w in ((i+0.5)/2048-1 for i in range(4096)))/(4096*pi)
                self.assertGreater(inverse.real,0.1)
                for i,x in enumerate(points):
                    actual = sample(coeff,carrier,x,t)
                    self.assertLess(abs(actual-(inverse if i==j else 0)),1e-7)
