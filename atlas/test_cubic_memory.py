"""Newton proposes points. Integer inequalities check the complete segments."""
import unittest
from math import sqrt

D = 10**6
ROOTS = [-round(D*sqrt(3)), 0, round(D*sqrt(3))]


def segment_ok(z, w, c, d):
    # All inputs are Gaussian integers scaled by D.
    def residual(pair, control):
        x, y = pair
        a, b = control
        return (abs(x**3-3*x*y*y-(3*x+a)*D**2)
                + abs(3*x*x*y-y**3-(3*y+b)*D**2))
    jump = sum(abs(x-y) for x,y in zip(z,w))
    size = sum(map(abs,z))
    return (max(residual(z,c),residual(w,d))
            + 3*size*jump**2 + jump**3 < D**3)


def follow(side, start, steps=16):
    assert D % steps == 0
    waypoints = [(0,0),(2,-2),(4,0),(2,2),(0,0)]
    z = (ROOTS[start],0)
    c = (0,0)
    for left,right in zip(waypoints,waypoints[1:]):
        for j in range(1,steps+1):
            d = tuple(side*(D//steps)*((steps-j)*a+j*b)
                      for a,b in zip(left,right))
            u = complex(*z)/D
            for _ in range(8):
                u -= (u**3-3*u-complex(*d)/D)/(3*u**2-3)
            w = round(D*u.real), round(D*u.imag)
            if not segment_ok(z,w,c,d):
                raise ValueError('segment failed')
            z,c = w,d
    if z[1] or z[0] not in ROOTS:
        raise ValueError('unexpected endpoint')
    return ROOTS.index(z[0])


class CubicMemory(unittest.TestCase):
    def test_lifts(self):
        self.assertTrue((ROOTS[2]-1)**2 < 3*D**2 < (ROOTS[2]+1)**2)
        for steps in (16,32):
            self.assertEqual([follow(1,i,steps) for i in range(3)], [1,0,2])
            self.assertEqual([follow(-1,i,steps) for i in range(3)], [0,2,1])

    def test_invisible_jump_rejected(self):
        # Exact endpoint controls alone would accept a switch between wells.
        self.assertFalse(segment_ok((0,0),(ROOTS[2],0),(0,0),(0,0)))
