"""Unequal angular advances and shared random affine bin maps."""
from collections import Counter
from itertools import combinations, product
from math import fsum, log, pi, sqrt
from unittest import TestCase
from atlas.test_echo_triples import tables
from atlas.test_pair_transfer import shift


def blocks(ds,K):
    xs = sorted(map(abs,ds),reverse=True)
    xs += [0]*((-len(xs))%K)
    return [xs[i:i+K] for i in range(0,len(xs),K)]


def delta(x,d):
    return (shift(x+d)-shift(x))/2


class DiffuseEcho(TestCase):
    def test_shared_matrix(self):
        # One shared row, three independent binary offsets, all triples.
        configs = [tuple(v^b for b in bs for v in row)
                   for row in tables(1) for bs in product(range(2),repeat=3)]
        for i,j,k in combinations(range(24),3):
            self.assertEqual(Counter((x[i],x[j],x[k]) for x in configs),
                             Counter({v:8 for v in product(range(2),repeat=3)}))

    def test_block_budget_and_sign(self):
        for n in (1,17,101,1023):
            ds = [(-1)**j*log(j+2)/(100*n) for j in range(n)]
            for K in (8,64,512):
                error = fsum((d-b[-1])**2 for b in blocks(ds,K) for d in b)
                self.assertLessEqual(error,K*max(map(abs,ds))**2+1e-16)
            for d in ds:
                self.assertAlmostEqual(delta(-.71+pi,-d),delta(.71,d))

    def test_nonuniform_variance_decomposition(self):
        # Enumerate all 32 maps for two blocks. Integrate conditional
        # means and variances with the same within-bin grid on each map.
        bs = blocks([.03/(i+1)**.3 for i in range(13)],8)
        def moments(d,e,label):
            xs = [pi*(label+(j+.5)/256) for j in range(256)]
            vals = [delta(x,d)-delta(x,e) for x in xs]
            mean = fsum(vals)/len(xs)
            return mean,fsum((v-mean)**2 for v in vals)/len(xs)
        data = {(d,e,l):moments(d,e,l) for b in bs for d in b
                for e in (0,b[-1]) for l in (0,1)}
        results = []
        for h in tables(1):
            for offsets in product(range(2),repeat=2):
                for use_min in (False,True):
                    ps = [data[d,b[-1] if use_min else 0,v^off]
                          for b,off in zip(bs,offsets) for d,v in zip(b,h)]
                    mus,vs = zip(*ps)
                    results.append((len(set(h))==2,use_min,fsum(mus),fsum(vs)))
        for good in (False,True):
            self.assertAlmostEqual(fsum(mu for ok,_,mu,_ in results if ok==good),0)
        mismatch = fsum(mu**2+v for _,diff,mu,v in results if diff)/32
        self.assertLessEqual(mismatch,3*fsum((d-b[-1])**2 for b in bs for d in b))
        total = fsum(mu**2+v for _,diff,mu,v in results if not diff)/32
        self.assertAlmostEqual(total,fsum(sum(v+u*u for u,v in
            (data[d,0,0],data[d,0,1]))/2 for b in bs for d in b))

    def test_dominant_lower_bound(self):
        from math import exp,floor
        from atlas.test_echo_noise import advantage
        for ds in ([.01,.001],[.002]*4,[.001,.0004,-.0003]):
            r = sqrt(fsum(d*d for d in ds))
            alpha = max(map(abs,ds))/r
            B = floor(alpha/(18*r))
            self.assertGreaterEqual(B,1)
            bound = 2*exp(-1/324)*alpha**4/(20*36**2*pi**2)
            self.assertGreater(advantage(ds,r,B),bound)
