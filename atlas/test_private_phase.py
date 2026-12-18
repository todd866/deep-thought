import unittest
from cmath import exp
from math import cos, pi
from itertools import product
from atlas.private_phase import chord, vertices, transition


class Private(unittest.TestCase):
    def test_direction(self):
        for w in (3,4,7,23):
            for k in range(-50,51):
                a = k*pi/13
                z = sum(p*exp(1j*(2*pi*j/w-a)) for j,p in chord(a,w))
                self.assertAlmostEqual(z.imag,0)
                self.assertGreaterEqual(z.real+1e-14,cos(pi/w))

    def test_grid_boundary_probabilities(self):
        for w in range(3,65):
            for j in range(-2*w,2*w):
                for _,p in chord(2*pi*j/w,w):
                    self.assertTrue(0 <= p <= 1)

    def test_full_register_distribution(self):
        for d,m in ((1,3),(2,2),(3,1)):
            vs = vertices(d)
            for inputs in product((0,.73,-2.1),repeat=d*m):
                dist = [1.]+[0.]*(2*d)
                for i,a in enumerate(inputs):
                    rows = [transition(v,i%d,a) for v in vs]
                    for row in rows:
                        self.assertGreaterEqual(min(row),0)
                        self.assertAlmostEqual(sum(row),1)
                    dist = [sum(p*q for p,q in zip(dist,col)) for col in zip(*rows)]
                for j in range(d):
                    z = sum(p*v[j] for p,v in zip(dist,vs))/(-1-1j)
                    z *= exp(-1j*sum(inputs[j::d]))
                    self.assertAlmostEqual(z.imag,0)
                    self.assertAlmostEqual(z.real,(4*(2*d+1))**(-m*d))
