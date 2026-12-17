from cmath import exp
from math import cos, sin, pi, sqrt, fsum, prod
from unittest import TestCase
from atlas.test_pair_transfer import shift


def position(x,z,t,n=1):
    return x+fsum(shift(u+t)-shift(u) for u in z)/(2*n)


def contrast(t,N=2048):
    return sum(exp(.5j*(shift(2*pi*j/N)-shift(2*pi*j/N-t)))
               for j in range(N))/N


class PhaseEcho(TestCase):
    def test_group_and_velocity(self):
        x,z,n = .8,[.1,3.8,-2.5,1.9],7
        for t in (0,.7,pi,2*pi,3.87):
            y = position(x,z,t,n)
            for s in (-t,.3,pi):
                self.assertAlmostEqual(position(y,[v+t for v in z],s,n),
                                       position(x,z,t+s,n))
            rate = sum(sqrt(3)*cos(v+t)/(1+3*sin(v+t)**2) for v in z)/n
            self.assertAlmostEqual((position(x,z,t+1e-5,n)-position(x,z,t-1e-5,n))/2e-5,rate)
        self.assertAlmostEqual(position(x,z,pi,n),x+sum(shift(v+pi) for v in z)/n)
        self.assertAlmostEqual(position(x,z,2*pi,n),x)

    def test_omitted(self):
        for u in (.4,1.3,4.6):
            for t in (0,.73,pi,2*pi):
                v = contrast(t)
                self.assertAlmostEqual(v.imag,0)
                integral = fsum(cos(u-position(0,[2*pi*j/512-t],t)) for j in range(512))/512
                self.assertAlmostEqual(integral,v.real*cos(u))
        self.assertAlmostEqual(abs(contrast(pi)),0)
        self.assertAlmostEqual(contrast(2*pi).real,1)

    def test_timing(self):
        for e in (.05,.01,.002):
            self.assertAlmostEqual(contrast(pi+e).real/e**2,15/64,delta=e**2)
            self.assertAlmostEqual((1-contrast(e).real)/e**2,3/8,delta=e**2)
            self.assertLessEqual(abs(contrast(pi+e)),3*e**2/8+1e-14)
            self.assertGreaterEqual(contrast(e).real,1-3*e**2/8-1e-14)

    def test_independent_errors(self):
        errors = [.1,-.02,.04,.14]
        leakage = abs(prod(contrast(pi+e) for e in errors))
        self.assertLessEqual(leakage,prod(3*e*e/8 for e in errors))
        echo = prod(contrast(2*pi+e) for e in errors)
        self.assertGreaterEqual(echo.real,1-3*sum(e*e for e in errors)/8)

    def test_global_contrast_bounds(self):
        for k in range(129):
            t = k*pi/64
            c = contrast(t,512).real
            self.assertGreaterEqual(c+1e-14,(3/8-9*pi*pi/256)*(1+cos(t)))
            self.assertLessEqual(c-1e-14,1-3/8*(1-cos(t)))

    def test_prime_snapshots(self):
        from math import log, remainder
        rates = [log(p) for p in (2,3,5)]
        t = pi/rates[0]
        factors = [contrast(w*t).real for w in rates]
        self.assertAlmostEqual(prod(factors),0)
        self.assertGreater(min(factors[1:]),0.01)
        for Q in (8,16,32,64):
            for k in range(1,Q**2+1):
                t = k*2*pi/rates[0]
                residuals = [remainder(t*w,2*pi) for w in rates[1:]]
                if max(map(abs,residuals)) <= 2*pi/Q:
                    break
            else:
                self.fail('no simultaneous return in pigeonhole window')
            fraction = prod(contrast(w*t).real for w in rates)
            self.assertGreaterEqual(fraction,1-3*pi**2/Q**2)
            self.assertLess(fraction,1)

    def test_certified_return(self):
        # Log p = 2 atanh((p-1)/(p+1)). Bound the remaining positive
        # terms by a geometric series with the first omitted denominator.
        from fractions import Fraction as R

        def bounds(p, terms=32):
            x = R(p-1,p+1)
            lo = 2*sum(x**(2*j+1)/(2*j+1) for j in range(terms))
            return lo, lo+2*x**(2*terms+1)/((2*terms+1)*(1-x*x))

        low, high = bounds(2)
        squared = 0
        for p, turns, error in [(3,2826,R(119,10000)), (5,4140,R(23,10000))]:
            a, b = bounds(p)
            self.assertLess(turns-error,1783*a/high)
            self.assertLess(1783*b/low,turns+error)
            if p == 3:
                self.assertLess(1783*b/low,turns-R(118,10000))
            squared += error**2
        self.assertLess(75*R(22,7)*squared,R(35,1000))

    def test_one_bit_revisit(self):
        from math import log, remainder
        d,e = [remainder(2*pi*1783*log(p)/log(2),2*pi) for p in (3,5)]
        self.assertLess(20*sqrt(3)*(abs(d)+abs(e)),pi)
        def shifts(t,N=512):
            return [(shift(z+t)-shift(z))/2 for z in
                    (2*pi*j/N for j in range(N))]
        xs, ys = shifts(d), shifts(e)
        flip = 20*fsum(abs(x+y) for x in xs for y in ys)/(pi*len(xs)*len(ys))
        self.assertGreater(flip,20*fsum(map(abs,xs))/(pi*len(xs)))
        self.assertGreater(flip,.31)
        # Direct binary readouts over a single period, including signed shifts.
        for r in [0,xs[0]+ys[0],xs[256]+ys[256],xs[113]+ys[29]]:
            N = 8192
            count = sum((sin(t)>0) != (sin(t+20*r)>0)
                        for t in (2*pi*(j+.5)/N for j in range(N)))
            self.assertAlmostEqual(count/N,20*abs(r)/pi,delta=2/N)

    def test_bandwidth_cost(self):
        from math import floor
        for d in (.01,.001,.0001):
            k = floor(pi/(sqrt(3)*d))
            avg = fsum(abs(shift(z+d)-shift(z))/2 for z in
                       (2*pi*j/2048 for j in range(2048)))/2048
            self.assertLessEqual(avg/pi,sqrt(3)*d/pi)
            self.assertGreater(k*avg/pi,.35)
