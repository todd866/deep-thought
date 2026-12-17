"""A matched pair of section boundaries can be perturbed without area change."""
from fractions import Fraction as Q
from math import cos,log,pi,sin
from unittest import TestCase

A,B = log(2)/log(5),log(3)/log(5)


def cut(y):
    return .1+.05*cos(2*pi*y)


def trace(n,offset):
    for i in range(1,n+1):
        y = .217+i*B
        x = (.313+i*A)%1
        yield cut(y) <= x < A+cut(y-B-offset)


def compare(n,offset):
    count = different = 0
    peak = 0
    for j,(x,y) in enumerate(zip(trace(n,0),trace(n,offset)),1):
        different += x != y
        count += y
        peak = max(peak,abs(count-j*A))
    return peak,different


class EchoBand(TestCase):
    def test_exact_step_with_boundaries(self):
        def lift(x,c):
            return x+int(x<c)
        for a in map(Q,('0.15','0.4','0.8')):
            for k in range(100):
                x = Q(k,100)
                y = (x+a)%1
                for u in (Q(1,20),Q(3,20)):
                    for v in (Q(1,20),Q(3,20)):
                        self.assertEqual(int(v<=y<a+u)-a,lift(x,u)-lift(y,v))

    def test_adaptive(self):
        x,c,total = Q(1,2),Q(1,10),0
        a = Q(37,101)
        for i in range(1,1001):
            y = (x+a)%1
            d = Q(1 if total%3==0 else 3,20)
            total += d<=y<a+c
            self.assertLess(abs(total-i*a),Q(11,10))
            x,c = y,d

    def test_nearby_and_shifted(self):
        n = 100000
        self.assertLess(compare(n,0)[0],1.1)
        self.assertEqual(compare(n,1e-9)[1],0)
        peak,count = compare(n,.125)
        self.assertGreater(peak,1.1)
        self.assertAlmostEqual(count/n,.2*abs(sin(pi*.125))/pi,delta=.001)

    def test_finite_record_bound(self):
        # Exact grid analogue. Shared starts and rational rotations.
        size,n = 100,13
        def bits(x,y,delta):
            for _ in range(n):
                x,y = (x+43)%size,(y+68)%size
                yield (5+y%11 <= x < 43+5+((y-68-delta)%size)%11)
        differing = positions = 0
        for x in range(size):
            for y in range(size):
                d = [u!=v for u,v in zip(bits(x,y,0),bits(x,y,1))]
                differing += any(d)
                positions += d[0]
        self.assertGreater(differing,0)
        self.assertLessEqual(differing,n*positions)
