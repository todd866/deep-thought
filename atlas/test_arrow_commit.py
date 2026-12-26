import unittest
from fractions import Fraction as F
from itertools import product
from random import Random
from atlas.arrow_commit import forests, bounds
from atlas.parity_arrow import SIGNS


class ArrowCommit(unittest.TestCase):
    def test_forest_fixed_point(self):
        rng = Random(155)
        for n in range(1,5):
            for _ in range(4):
                counts = [[rng.randrange(1,6) for _ in range(n+2)] for _ in range(n)]
                rows = [[F(x,sum(row)) for x in row] for row in counts]
                weights = [forests(rows,i) for i in range(n)]
                self.assertEqual(len(set(map(sum,weights))),1)
                a = [x/(x+y) for x,y in weights]+[1,0]
                for i,row in enumerate(rows):
                    self.assertEqual(a[i],sum(x*y for x,y in zip(row,a)))

    def test_all_two_state_readers(self):
        # One biased bit per step. Omit graphs with nonabsorbing classes.
        for edges in product(range(4),repeat=4):
            def masses(p):
                return forests([[p*(edges[2*i]==j)+(1-p)*(edges[2*i+1]==j)
                                for j in range(4)] for i in range(2)])
            a,b = masses(F(2,3))
            c,d = masses(F(1,3))
            if a+b:
                self.assertGreaterEqual((b/(a+b)+c/(c+d))/2,F(1,5))

    def test_block_ratio(self):
        for r in [F(1,8), F(1,2), F(3,4)]:
            ratios = []
            for word in product((1,-1),repeat=6):
                q = F(1)
                for i,z in enumerate(word):
                    q *= (1+r*z*SIGNS[i])/(1+r*z*SIGNS[-i])
                ratios.append(q)
            self.assertEqual(max(ratios),((1+r)/(1-r))**2)
            self.assertEqual(min(ratios)*max(ratios),1)

    def test_thresholds(self):
        for m,p in [(2,F(1,5)),(3,F(1,10)),(5,F(1,10))]:
            n,states,h,err = bounds(m,p,F(1,100))
            r = (1-2*p)**m
            mu = 2*r**3/(3*m)
            for base,k in [(((1+r)/(1-r))**2,n), ((1+mu)/(1-mu),h)]:
                self.assertLess(base**(k-1),99)
                self.assertGreaterEqual(base**k,99)
            self.assertLessEqual(err,F(1,100))
            self.assertEqual(states,(15*m-1)*(2*h-1))
