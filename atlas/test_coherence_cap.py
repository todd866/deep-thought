"""Exact sine brackets and numerical tests of the replacement phase map."""
from fractions import Fraction as Q
from math import atan2, cos, pi, sin, sqrt
import unittest


def sinc(x):
    return sin(x)/x


def density(x, ratio, coherence):
    # Average Poisson kernel on [x-a,x+a] by continuous phase differences.
    a = pi/ratio
    lam = coherence/sinc(a)
    def correction(t):
        return atan2(lam*sin(t), 1-lam*cos(t))
    return 1+(correction(x+a)-correction(x-a))/a


class CoherenceCap(unittest.TestCase):
    def test_exact_brackets(self):
        lo, hi = Q(314,100), Q(22,7)
        self.assertLess(1-(lo/40)**2/6+(hi/40)**4/120,Q(999,1000))
        self.assertGreater(1-(hi/41)**2/6,Q(999,1000))
        self.assertEqual((1+Q(999,1000))/(1-Q(999,1000)),1999)

    def test_poisson_arc(self):
        for ratio,goal in [(2,.5),(7,.90),(41,.999)]:
            # Integrate across sharp arc edges with a grid refined near each edge.
            a = pi/ratio
            def integral(f):
                def rec(l,r,fl,fm,fr,approx,depth):
                    mid = (l+r)/2
                    u,v = f((l+mid)/2),f((mid+r)/2)
                    left = (mid-l)*(fl+4*u+fm)/6
                    right = (r-mid)*(fm+4*v+fr)/6
                    if depth == 0 or abs(left+right-approx) < 1e-13:
                        return left+right
                    return (rec(l,mid,fl,u,fm,left,depth-1)
                            + rec(mid,r,fm,v,fr,right,depth-1))
                return sum(rec(l,r,f(l),f((l+r)/2),f(r),0,30)
                           for l,r in [(0,a),(a,pi)])/pi
            def rho(t):
                v = density(t,ratio,goal)
                self.assertTrue(0 < v < ratio)
                return v
            self.assertAlmostEqual(integral(rho),1,places=9)
            self.assertAlmostEqual(integral(lambda t: rho(t)*cos(t)),goal,places=9)

            second = integral(lambda t: rho(t)*cos(2*t))
            self.assertAlmostEqual(second,goal**2*a*cos(a)/sin(a),places=9)
            self.assertLess(second,goal**2)

    def test_volume_vs_phase(self):
        self.assertLess(sinc(pi/40),.999)
        self.assertGreater(sinc(pi/41),.999)
        self.assertGreater(sinc(pi/(sqrt(41)**2)),.999)


def certificate(moments, error):
    """Input real parts in one fixed phase frame, with common absolute error."""
    n = len(moments)+1
    return 1+sum(Q(2*(n-j),n)*x for j,x in enumerate(moments,1))-(n-1)*error


class HarmonicCertificate(unittest.TestCase):
    def test_closed_form(self):
        r = Q(999,1000)
        for n in (2,8,32,64,256):
            bound = certificate([r**j for j in range(1,n)],0)
            self.assertEqual(bound,1999-2*r*(1-r**n)/(n*(1-r)**2))

    def test_robust(self):
        r = Q(999,1000)
        e = Q(1,1000)
        data = [r**j + (-1)**j*e for j in range(1,64)]
        v = certificate(data,e)
        self.assertGreater(v,62)
        self.assertLessEqual(v,certificate([r**j for j in range(1,64)],0))
