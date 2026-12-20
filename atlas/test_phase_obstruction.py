"""Algebra checks for the record sphere and the two local phase conventions."""
from cmath import exp
from math import sqrt
from unittest import TestCase


def record(x):
    a,b = x
    return abs(a)**2-abs(b)**2, 2*a.conjugate()*b


def lift(t,z):
    if t >= 0:
        a = sqrt((1+t)/2)
        return a,z/(2*a)
    b = sqrt((1-t)/2)
    return z.conjugate()/(2*b),b


class TestPhase(TestCase):
    def test_local(self):
        for k in range(-10,11):
            t = k/10
            for j in range(20):
                z = sqrt(1-t*t)*exp(1j*j)
                x = lift(t,z)
                for phase in [1,1j,-1,exp(0.32j)]:
                    h,w = record(tuple(phase*a for a in x))
                    self.assertAlmostEqual(h,t)
                    self.assertAlmostEqual(w,z)
                y = (-x[1].conjugate(),x[0].conjugate())
                h,w = record(y)
                self.assertAlmostEqual(h,-t)
                self.assertAlmostEqual(w,-z)

    def test_seam(self):
        eps = 1e-10
        north = lift(eps,-1)
        south = lift(-eps,-1)
        self.assertAlmostEqual(sum(abs(a-b)**2 for a,b in zip(north,south)),4)
        self.assertAlmostEqual(sum(abs(a+b)**2 for a,b in zip(north,south)),0)
