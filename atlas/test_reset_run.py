from fractions import Fraction as F
from itertools import product
import unittest
from atlas.reset_run import step, pair, certificate


class ResetRun(unittest.TestCase):
    def test_stationary_covariance(self):
        for m, q, p in product(range(2,8), [F(0), F(2,3), F(1)], [F(0), F(1,4), F(1,2)]):
            mu = p+(1-2*p)/m
            for lag in range(1, 2*m):
                self.assertEqual(pair(m,q,p,lag)-mu**2,
                                 (1-2*p)**2*q**lag*(m*(lag%m == 0)-1)/m**2)

    def test_contrasts(self):
        q, p = F(4,5), F(1,10)
        for m in range(2, 6):
            mu = p+(1-2*p)/m
            cov = [None]+[pair(m,q,p,k)-mu**2 for k in range(1,2*m)]
            for v in product(range(-2,3), repeat=m):
                if sum(v) or not any(v):
                    continue
                for i in range(m):
                    score = sum(v[j]*q**(m-1-j)*cov[i+j+1] for j in range(m))
                    self.assertEqual(score, v[m-1-i]*(1-2*p)**2*q**(m+i)/m)
                best = max(range(m), key=lambda j: abs(v[j]))
                margin = abs(v[best])*(1-2*p)**2*q**(2*m-1-best)/m/sum(map(abs,v))
                self.assertGreaterEqual(margin, certificate(m,q,p)[0])

    def test_uniform_recovery(self):
        for m, q in product(range(2,7), [F(1,10), F(3,4), F(19,20)]):
            d, b, length, gap = certificate(m,q,F(1,8))
            self.assertGreater(4*q**(b-1), d)
            self.assertLessEqual(4*q**b, d)
            self.assertEqual((length,gap), (b+2*m,d/4))
            x = [F(1)]+[F(0)]*(m-1)
            for _ in range(b):
                x = step(x,q)
            self.assertEqual(x, [(1-q**b)/m+q**b*(i==b%m) for i in range(m)])

    def test_endpoints(self):
        for q, p in [(0,0), (1,0), (F(1,2),F(1,2))]:
            with self.assertRaises(ValueError):
                certificate(4,q,p)
