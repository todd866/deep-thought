from fractions import Fraction as Q
from itertools import product
from unittest import TestCase
from atlas.smooth_joint import encode, decode


def periodic_grid(d, depth):
    """Exact cell means of one minus four times signed distance to the nearest wall."""
    n = 2**depth
    for path in product(range(2**d), repeat=depth):
        cell = tuple(sum(((v>>i)&1)*2**(depth-j-1) for j,v in enumerate(path))
                     for i in range(d))
        gaps = [min(abs(2*i+1-w)-1 for w in (n//2,3*n//2))//2 for i in cell]
        sign = (-1)**sum(n//4 <= i < 3*n//4 for i in cell)
        j = min(gaps)
        yield cell, 1-4*sign*(j+Q(1,1+gaps.count(j)))/n


class PhaseTorus(TestCase):
    def test_periodic_floor(self):
        for d,depth in ((2,3),(2,5),(3,4)):
            law = dict(periodic_grid(d, depth))
            n = 2**depth
            for i in range(d):
                totals = {}
                for x,v in law.items():
                    key = x[:i]+x[i+1:]
                    totals[key] = totals.get(key,0)+v
                    y = list(x)
                    y[i] = (x[i]+1)%n
                    self.assertLessEqual(abs(law[tuple(y)]-v),Q(4,n))
                self.assertEqual(set(totals.values()),{n})
            bits = encode(law.values(),d,depth,critical="torus")
            out = decode(bits,d,depth,critical="torus")
            self.assertEqual(sum(out),n**d)
            for v,y in zip(law.values(),out):
                self.assertGreaterEqual(v,Q(1,8*n))
                self.assertGreaterEqual(y,v/2)
                self.assertLessEqual(abs(v-y),Q(1,48*n))

    def test_reciprocal_crossings(self):
        # Piecewise constant line densities, exact integration over common mass intervals.
        for p in product(range(1,5),repeat=4):
            q = p[::-1]
            f = [sum(p[:i]) for i in range(5)]
            g = [sum(q[:i]) for i in range(5)]
            e = max(abs(a-b) for a,b in zip(f,g))
            cost = Q(0)
            for i,j in product(range(4),repeat=2):
                a, b = max(f[i],g[j]), min(f[i+1],g[j+1])
                if a < b:
                    u,v = [i-j+Q(t-f[i],p[i])-Q(t-g[j],q[j]) for t in (a,b)]
                    cost += (b-a)*(u*u+u*v+v*v)/3
            self.assertLessEqual(cost,e*e*sum(Q(1,x) for x in p))

    def test_depth_guard(self):
        with self.assertRaises(ValueError):
            encode([1]*16,2,2,critical="torus")
