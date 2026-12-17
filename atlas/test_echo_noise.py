"""Independent Gaussian errors in X at each reading, before thresholding."""
from math import cos, exp, floor, fsum, log, pi, prod, remainder, sqrt
from unittest import TestCase
from atlas.test_pair_transfer import shift


def increments(d,n=512):
    return [(shift(z+d)-shift(z))/2 for z in (2*pi*j/n for j in range(n))]


def advantage(ds,sigma,B):
    """Square-wave correlation series truncated at k B sigma >= 9."""
    grids = [increments(d) for d in ds]
    def factor(k,g):
        return fsum(cos(k*B*x) for x in g)/len(g)
    return 2/pi**2*fsum(exp(-(k*B*sigma)**2)*
                        (1-prod(factor(k,g) for g in grids))/k**2
                        for k in range(1,1+int(9/(B*sigma)),2))


class EchoNoise(TestCase):
    def test_direct_gaussian_integral(self):
        # The signed distance to the nearest period gives the flip fraction.
        sigma,B = .06,9
        dx = increments(.071,128)
        step = .002
        diffs = [sqrt(2)*sigma*step*j for j in range(-4000,4001)]
        weights = [exp(-u*u/(4*sigma**2)) for u in diffs]
        def flip(u):
            return abs(remainder(B*u,2*pi))/pi
        gain = fsum(w*(fsum(flip(u+x) for x in dx)/len(dx)-flip(u))
                    for u,w in zip(diffs,weights))/(2*fsum(weights))
        self.assertAlmostEqual(gain,advantage([.071],sigma,B),delta=1e-6)

    def test_dimension_and_noise(self):
        for m in (1,4,64,256):
            for r,sigma in ((.04,.01),(.04,.04),(.004,.04),(.0004,.04)):
                ds = [r/sqrt(m)]*m
                B = floor(.5/max(r,sigma))
                gain = advantage(ds,sigma,B)
                self.assertGreater(gain,exp(-.25)/(160*pi**2)*min(1,(r/sigma)**2))
                self.assertLess(gain,min(.5,3/8*(r/sigma)**2))
                self.assertLessEqual(gain,.5*exp(-(B*sigma)**2))

    def test_resolution_limit(self):
        ds = [remainder(2*pi*1783*log(p)/log(2),2*pi) for p in (3,5)]
        for sigma in (.02,.05,.1):
            gain = advantage(ds,sigma,20)
            self.assertGreater(gain,advantage(ds,sigma,200))
            self.assertGreater(gain,0)
