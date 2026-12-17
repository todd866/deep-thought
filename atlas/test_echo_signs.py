"""Exact small sign ensembles plus independent Gaussian limit checks."""
from itertools import product
from math import cos, erf, exp, fsum, log, pi, prod, sin, sqrt
from unittest import TestCase
from atlas.test_pair_transfer import shift


def speed(z):
    return sqrt(3)*cos(z)/(1+3*sin(z)**2)


def walsh(row):
    y = list(row)
    h = 1
    while h < len(y):
        for j in range(0,len(y),2*h):
            for i in range(j,j+h):
                y[i],y[i+h] = y[i]+y[i+h],y[i]-y[i+h]
        h *= 2
    return y


def limits():
    cut = sqrt(log(11/8)/(1/2-4/11))
    full = .5+(erf(cut/2)-erf(cut/sqrt(5.5)))/2
    binary = .5+2/pi**2*fsum((exp(-(.9*k)**2)-exp(-11*(.9*k)**2/8))/k**2
                             for k in range(1,21,2))
    return full,binary


class SignEcho(TestCase):
    def test_profile(self):
        zs = [2*pi*i/4096 for i in range(4096)]
        self.assertAlmostEqual(fsum(speed(z)**2 for z in zs)/len(zs),.75)
        for d in (.06,-.01):
            for z in zs:
                self.assertLessEqual(abs((shift(z+d)-shift(z))/2-d*speed(z)),1.75*d*d)

    def test_two_copy_identity(self):
        # Pairwise independent torus phases U+jV, via a prime quadrature grid.
        n,m,t = 11,5,.6
        rows = [[speed(2*pi*((u+j*v)%n)/n)/sqrt(m) for j in range(m)]
                for u in range(n) for v in range(n)]
        def square(s):
            xs = [t*fsum(a*b for a,b in zip(s,row)) for row in rows]
            return (fsum(map(cos,xs))**2+fsum(map(sin,xs))**2)/len(xs)**2
        by_signs = fsum(square(s) for s in product((-1,1),repeat=m))/2**m
        by_pairs = fsum(prod(cos(t*(x-y)) for x,y in zip(a,b))
                         for a in rows for b in rows)/len(rows)**2
        self.assertAlmostEqual(by_signs,by_pairs)

    def test_exceptional_signs(self):
        # Discrete derivative surrogate with the same variance and global
        # random sign. All Walsh rows are equally likely.
        for m in (8,16):
            scale = sqrt(.75/m)
            vals = [cos(scale*i) for i in range(m+1)]
            def contrast(s):
                return sum(vals[abs(x)] for x in walsh(s))/m
            special = contrast([1]*m)
            self.assertAlmostEqual(special,(m-1+vals[m])/m)
            avg = fsum(contrast(s) for s in product((-1,1),repeat=m))/2**m
            self.assertAlmostEqual(avg,cos(scale)**m)
            self.assertGreater(special,avg)

    def test_gaussian_limits(self):
        full,binary = limits()
        self.assertAlmostEqual(full,.53844706)
        self.assertAlmostEqual(binary,.52362881)
        # Integrate the two Gaussian densities and a triangular sensor directly.
        step = .001
        values = [0.,0.]
        for i in range(-15000,15000):
            x = step*(i+.5)
            p,q = [exp(-x*x/(2*v))/sqrt(2*pi*v) for v in (2,2.75)]
            values[0] += abs(p-q)*step/4
            values[1] += (q-p)*abs((.9*x+pi)%(2*pi)-pi)/pi*step/2
        for target,v in zip((full,binary),values):
            self.assertAlmostEqual(target,.5+v,delta=1e-7)
