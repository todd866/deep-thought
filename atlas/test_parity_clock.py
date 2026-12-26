from fractions import Fraction as F
from itertools import combinations, product
import unittest
from atlas.parity_clock import probes, covariance, moment, sample, evaluate, margin


class ParityClock(unittest.TestCase):
    def test_invisible(self):
        for m in range(2,7):
            for h in range(1,m):
                for xs in combinations(range(2*m),h):
                    self.assertEqual(moment(m,1,xs),0)

    def test_exact_blocks(self):
        for m in range(2,9):
            n = m-1
            for r in [F(1),F(-1,2),F(1,3),F(0)]:
                cov = covariance(m,r,*probes(m))
                for i,j in product(range(2*n), repeat=2):
                    expected = 0
                    if i<n and j<n:
                        expected = r*(i==j)/(4*m)
                    if i>=n and j>=n:
                        expected = r*r*(m*(i==j)-1)/(4*m*m)
                    self.assertEqual(cov[i][j],expected)
                self.assertEqual(margin(cov),1/(4*m*n*(1/abs(r)+m/r**2)) if r else 0)

    def test_partial_rank(self):
        for m in range(2,8):
            for h in range(1,m):
                left = [x for i in range(1,h+1) for x in combinations(range(-m,0),i)]
                right = [tuple(-1-j for j in x) for x in left]
                cov = covariance(m,1,left,right)
                nz = [(i,j) for i,row in enumerate(cov) for j,v in enumerate(row) if v]
                self.assertEqual(len(nz),max(0,2*h-m+1))
                self.assertEqual(len(set(i for i,j in nz)),len(nz))
                self.assertEqual(len(set(j for i,j in nz)),len(nz))

    def test_packing(self):
        m,n = 3,500
        bits = sample(m,n*16,17)
        left,right = probes(m)
        def col(xs):
            return [sum(bits[16*b+2*m+j] for j in xs)%2 for b in range(n)]
        def cross(x,y):
            return F(n*sum(a*b for a,b in zip(x,y))-sum(x)*sum(y),n*n)
        self.assertEqual(evaluate(bits,m)[0],margin([[cross(col(x),col(y)) for y in right] for x in left]))

    def test_fixed_simulation(self):
        g,p = evaluate(sample(5,26*3000000,731),5)
        self.assertTrue(F(207,100000)<g<F(208,100000))
        self.assertLess(p,F(7,10**10))
