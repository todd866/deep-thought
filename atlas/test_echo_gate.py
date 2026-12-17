"""Intrinsic registration on the lifted log-prime orbit."""
from math import exp, hypot, log, log1p, pi, remainder, sqrt
from unittest import TestCase
from atlas.test_echo_entries import visits


def fraction(m,R,L):
    if L >= 2*R:
        return 0.
    return exp((m-1)/2*log1p(-(L/(2*R))**2))


class EchoGate(TestCase):
    def test_gate_and_interleaving(self):
        a,b = log(5),log(2)
        v = hypot(a,b)
        R,L = .4,.6
        rho = sqrt(R*R-L*L/4)
        outer = list(visits(100000,R))
        inner = list(visits(100000,rho))
        writes = [t+L/v for t,d,_ in outer if v*d>L]
        self.assertEqual(len(writes),len(inner))
        self.assertAlmostEqual(len(writes)/len(outer),fraction(2,R,L),delta=.001)
        last = 0.
        for (entry,d,_),t in zip(inner,writes):
            self.assertLess(last,entry)
            self.assertGreater((t-entry)*v,L/2)
            self.assertLess((t-entry)*v,L)
            x,y = remainder(a*t,2*pi),remainder(b*t,2*pi)
            self.assertLess(hypot(x,y),R)
            self.assertAlmostEqual(hypot(x-L*a/v,y-L*b/v),R,delta=1e-8)
            last = t

    def test_clock_change(self):
        # Traverse the line at s(u)=u+u², where s is arc length.
        v = hypot(log(5),log(2))
        L = .6
        def clock(s):
            return 2*s/(1+sqrt(1+4*s))
        intervals = []
        for t,d,_ in visits(500,.4):
            if d*v <= L:
                continue
            a,b = clock(v*t),clock(v*t+L)
            self.assertAlmostEqual((b-a)*(1+a+b),L)
            self.assertLess(b,clock(v*(t+d)))
            intervals.append(b-a)
        self.assertGreater(intervals[0],3*intervals[-1])

    def test_tangent_and_scale(self):
        self.assertEqual(fraction(3,.5,1),0)
        for c in (.25,1,2,4):
            self.assertAlmostEqual(fraction(1000000,1,c/1000),exp(-c*c/8),delta=1e-6)
        for m in (2,3,16,1024):
            L = 2*sqrt(1-2**(-2/(m-1)))
            self.assertAlmostEqual(fraction(m,1,L),.5)
