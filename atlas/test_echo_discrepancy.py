"""Compare transverse section counts with phase-gate crossings."""
from math import ceil, floor, hypot, log, pi, sqrt
from unittest import TestCase
from atlas.test_echo_entries import visits


def planar(alpha,width,n,offset=0):
    for j in range(1,n+1):
        x = offset+j*alpha
        yield ceil(x+width/2)-floor(x-width/2)-1


def spatial(n):
    # log 2 reference. Radius tuned to exactly one expected hit per turn.
    a,b,c = log(2),log(3),log(5)
    v = hypot(a,b,c)
    e = a/v
    r2 = e/pi
    bound = sqrt(r2)/e
    for j in range(1,n+1):
        x,y = j*b/a,j*c/a
        hits = 0
        for i in range(ceil(x-bound),floor(x+bound)+1):
            for k in range(ceil(y-bound),floor(y+bound)+1):
                u,w = x-i,y-k
                if u*u+w*w-((u*b+w*c)/v)**2 < r2:
                    hits += 1
        yield hits


def extrema(counts,mean):
    lo = hi = total = 0
    for i,n in enumerate(counts,1):
        total += n
        lo,hi = min(lo,total-i*mean),max(hi,total-i*mean)
    return lo,hi


class EchoDiscrepancy(TestCase):
    def test_tuned(self):
        alpha = log(2)/log(5)
        for k in (-7,-2,1,3,8):
            width = (k*alpha)%1
            for offset in (.173,.53):
                lo,hi = extrema(planar(alpha,width,10000,offset),width)
                self.assertLess(max(-lo,hi),abs(k)+1e-8)

    def test_qualifications(self):
        a,b = log(5),log(2)
        R,L = .4,.6
        width = sqrt(R*R-L*L/4)*hypot(a,b)/(pi*a)
        hits = list(planar(b/a,width,9999))
        actual = [round(t*a/(2*pi)) for t,d,_ in visits(10000,R) if d*hypot(a,b)>L]
        self.assertEqual([i for i,n in enumerate(hits,1) if n],actual)

    def test_integer_mean_is_insufficient(self):
        lo,hi = extrema(spatial(10000),1)
        self.assertGreater(hi-lo,5)

    def test_matched_slab(self):
        a,b,c = log(2),log(3),log(5)
        e = a/hypot(a,b,c)
        rho = sqrt(4*pi*e)
        R = (rho+pi)/2
        L = 2*sqrt(R*R-rho*rho)
        self.assertLess(R,pi)
        self.assertLess(L*e,pi)
        self.assertAlmostEqual((R*R-L*L/4)/(4*pi*e),1)
        pulse = L*e/(2*pi)
        for start in (.0,.17,.81):
            for n in (1,100,10000):
                self.assertEqual(ceil(start+n-pulse)-ceil(start-pulse),n)
