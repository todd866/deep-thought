from math import pi,cos
from random import Random
from unittest import TestCase

from models.square_clique import polygon
from models.square_harmonics import gap_interval,independent,LIMIT,regular,pair


class HarmonicTest(TestCase):
    def test_sampling(self):
        diagonal = independent([(0,1)])
        for n in range(3,50):
            points = [(j*pi/n,1) for j in range(n)]
            self.assertAlmostEqual(regular(n),polygon(n))
            iid = independent(points)
            self.assertAlmostEqual(n*iid,(n-1)*regular(n)+diagonal)
            self.assertAlmostEqual(gap_interval(points,n)[0],1/(pi*(16*n*n-1)))
            self.assertLess(iid,LIMIT)
            self.assertGreater(regular(n),LIMIT)

    def test_asymmetric_atoms(self):
        rng = Random(194)
        for n in (1,2,5,13,27):
            p = [(rng.uniform(-10,10),rng.random()) for _ in range(n)]
            observed = LIMIT-independent(p)
            for k in (1,4,64,512):
                low,high = gap_interval(p,k)
                self.assertLessEqual(low,observed+1e-13)
                self.assertLessEqual(observed,high+1e-13)
            self.assertAlmostEqual(independent(p),independent([(a+.613,w) for a,w in p]))

    def test_one_harmonic(self):
        for k in (1,3,8):
            points = [(i*pi/256,1+.8*cos(2*k*i*pi/256)) for i in range(256)]
            expected = .16/(pi*(16*k*k-1))
            self.assertAlmostEqual(gap_interval(points,128)[0],expected)
            self.assertAlmostEqual(LIMIT-independent(points),expected,places=5)

    def test_arc_stability(self):
        rng = Random(502)
        for n in range(3,32):
            points = sorted(rng.random()*pi for _ in range(n))
            arcs = [(points[(i+j)%n]+pi*((i+j)//n)-points[i],j*pi/n)
                    for i in range(n) for j in range(1,n)]
            gap = regular(n)-sum(pair(d) for d,_ in arcs)/len(arcs)
            self.assertGreaterEqual(gap,sum((d-m)**2 for d,m in arcs)/(64*len(arcs)))
