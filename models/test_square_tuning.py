from fractions import Fraction as F
from itertools import product
from math import acos,cos,sin,sqrt
from unittest import TestCase

from models.square_tuning import cases,guarantee
from models.square_idle import weights


def gate(state,angles):
    s,y,u = state
    a,c = angles
    t = cos(a)*s+sin(a)*u
    return (sin(c)*y-cos(c)*t,cos(c)*y+sin(c)*t,sin(a)*s-cos(a)*u)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def signed_output(n,angles,offsets,jitter):
    # Average every physical input and every noise sign, including the write.
    choices = [tuple(a+e+jitter*s for a,e,s in zip(angles,offsets,signs))
               for signs in product((-1,1),repeat=2)]
    def active(v):
        return tuple(sum(row)/4 for row in zip(*(gate(v,c) for c in choices)))
    total = [0.,0.,0.]
    for word in product((-1,0,1),repeat=n):
        v = active((0,0,1))
        mass = 1.
        for sign in word:
            if sign:
                v = active((v[0],v[1],v[2]*sign))
                mass /= 4
            else:
                mass /= 2
        for i,x in enumerate(v):
            total[i] += mass*x
    return total


class TuningTest(TestCase):
    def test_finite(self):
        self.assertEqual([(m,int(a*10**6),int(b*10**6)) for m,a,b in cases()],
                         [(27,999112,999006),(33,999862,999129)])

    def test_unchanged_readout(self):
        angles = (acos(-3/5),acos(5/13))
        for n in range(1,5):
            nominal = signed_output(n,angles,(0,0),0)
            energy = float(sum(v*v for v in weights(n,F(1,2))))
            norm = sqrt(dot(nominal,nominal))
            lower = F(int(norm**2/energy*10**10),10**10)
            expected = guarantee(n,2,lower,F(1,100),F(1,20))
            for offsets in product((-.01,.01),repeat=2):
                actual = signed_output(n,angles,offsets,.05)
                self.assertGreaterEqual(dot(actual,nominal)/norm/sqrt(energy),expected)

    def test_angle_speed(self):
        # Every coordinate basis vector and a normalized superposition.
        for x in [(1,0,0),(0,1,0),(0,0,1),(2/3,-1/3,2/3)]:
            for a,c in product((0,.3,1.7,3.),repeat=2):
                v = gate(x,(a,c))
                u = gate(x,(a+.03,c-.04))
                self.assertAlmostEqual(dot(v,v),1)
                self.assertLessEqual(sum((r-s)**2 for r,s in zip(v,u)),.05**2+1e-14)

    def test_depolarization(self):
        from models.square_tuning import depolarized_squared
        for n in range(15):
            w = weights(n,F(1,2))
            self.assertEqual(depolarized_squared(n,7),
                             sum(x*x*F(6,7)**(2*k+2) for k,x in enumerate(w))/sum(x*x for x in w))
        self.assertLess(depolarized_squared(4096),F(998,1000)**2)
