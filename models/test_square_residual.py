from fractions import Fraction
from itertools import combinations
import unittest
from models.square_cone import classify,dot
from models.square_residual import isolate,score_gap,simplex_pair


class Residual(unittest.TestCase):
    def test_every_pair(self):
        for n in range(3,11):
            for rho in (Fraction(1,8),Fraction(1,10**12)):
                v = simplex_pair(n,rho)
                self.assertEqual(classify(v),(n-1,[list(range(n))]))
                for i,j in combinations(range(n),2):
                    w = isolate(n,rho,i,j)
                    self.assertEqual(dot(v[i],v[i]),dot(w[i],w[i]))
                    for k in range(n):
                        if k not in (i,j):
                            self.assertEqual(dot(v[i],v[k]),dot(w[i],w[k]))
                        if k!=i:
                            self.assertEqual(v[k],w[k])
                    u = dot(v[i],v[j])
                    z = dot(w[i],w[j])
                    self.assertGreater(z,0)
                    self.assertGreaterEqual((u-z)**2*(1+rho*rho)**2,
                                            rho**4*dot(v[i],v[i])*dot(v[j],v[j]))
                    self.assertGreaterEqual(score_gap(v[i],v[j],w[i],w[j]),float(rho)/96)

    def test_invalid(self):
        for r in (0,-1,Fraction(1,7)):
            with self.assertRaises(ValueError):
                simplex_pair(8,r)

    def test_disjoint_copies(self):
        for n in (11,12):
            rho = Fraction(1,8)
            v = simplex_pair(n,rho)
            w = v.copy()
            marked = {(i,i+1) for i in range(n//2,n-1,2)}
            for i,j in marked:
                w[i] = w[j]
            for i,j in combinations(range(n),2):
                self.assertEqual(dot(v[i],v[j])!=dot(w[i],w[j]),(i,j) in marked)
