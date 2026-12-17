"""Exact periodic quadrature of the initial stretching derivative.

Each Jacobian entry has coordinate degree at most one in Fourier space.
Cubic products therefore have degree at most three in each coordinate.
The four fourth roots of unity integrate all such modes exactly.
"""
from fractions import Fraction as Q
from itertools import product
import unittest

CIRCLE = [(0, 1), (1, 0), (0, -1), (-1, 0)]  # sin, cos


def gradients(point, e, nu):
    (sx, cx), (sy, cy), (sz, cz) = point
    j = ((0, -sy, (1+e)*cz), (cx, 0, -sz), (-sx, cy, 0))
    # Gradient of (-e sin y cos z, -e sin z cos x, 0).
    h = ((0, -e*cy*cz, e*sy*sz), (e*sz*sx, 0, -e*cz*cx), (0, 0, 0))
    return j, tuple(tuple(b-nu*a for a,b in zip(u,v)) for u,v in zip(j,h))


def curl(j):
    return j[2][1]-j[1][2], j[0][2]-j[2][0], j[1][0]-j[0][1]


def contract(a, j, b):
    return sum(a[i]*j[i][k]*b[k] for i,k in product(range(3), repeat=2))


def values(point, e, nu):
    j, h = gradients(point, e, nu)
    w, dw = curl(j), curl(h)
    return (contract(w,j,w),
            contract(dw,j,w)+contract(w,h,w)+contract(w,j,dw))


class BrokenPair(unittest.TestCase):
    def test_exact_mean(self):
        # Each output has degree <= 3 in e and <= 1 in nu.
        # A 4 x 2 grid proves the polynomial identities by interpolation.
        for e,nu in product((-2,-1,0,1), (0,1)):
            pairs = [values(p,e,nu) for p in product(CIRCLE,repeat=3)]
            self.assertEqual(sum(v for v,_ in pairs), 0)
            self.assertEqual(Q(sum(w for _,w in pairs),64), Q(e*e,2))
            self.assertEqual(pairs[0][1]+pairs[42][1], 4*e*(1+e))

    def test_affine_cell(self):
        # The affine continuation is cubic or lower in each parameter.
        for e, nu, t in product((-2, -1, 0, 1), (0, 1, 2, 3), (-1, 0, 1, 2)):
            total = 0
            for p in product(CIRCLE, repeat=3):
                j, h = gradients(p, e, nu)
                m = tuple(tuple(a+t*b for a,b in zip(u,v)) for u,v in zip(j,h))
                w = curl(m)
                total += contract(w, m, w)
            self.assertEqual(Q(total, 64), Q(e*e*t*(1-nu*t)**2, 2))
