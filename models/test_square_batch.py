import unittest
from itertools import combinations
from math import pi,sqrt
from random import Random
from models.square_batch import batched
from models.square_harmonics import pair


class Batch(unittest.TestCase):
    def check_case(self,x,eps,rng):
        n = len(x)
        for rounds in (1,2,3):
            calls,seen = [],set()
            def oracle(edges):
                self.assertFalse(seen.intersection(edges))
                self.assertEqual(len(edges),len(set(edges)))
                calls.append(len(edges))
                seen.update(edges)
                return {(i,j):pair(x[i]-x[j])+rng.choice((-eps,eps)) for i,j in edges}
            predict = batched(n,oracle,eps,rounds)
            self.assertLessEqual(len(calls),rounds)
            if rounds==2:
                w = round(n**(1/3))
                k = (n+w-1)//w
                self.assertLessEqual(len(seen),2*n+n*(w-1)//2+4*k*k)
            if rounds==3:
                self.assertLessEqual(len(seen),4*n-3)
            for i,j in combinations(range(n),2):
                self.assertLessEqual(abs(predict(i,j)-pair(x[i]-x[j])),140*eps+1e-14)
                self.assertEqual(predict(i,j),predict(j,i))

    def test_schedules(self):
        rng = Random(113)
        for n in (3,8,29,71):
            for spread in (0.,.0001,.09,.17,pi):
                x = [rng.choice((0.,pi/2))+rng.uniform(-spread,spread) for _ in range(n)]
                self.check_case(x,1e-7,rng)
                self.check_case(x,.0006,rng)

    def test_hidden_edge(self):
        for eps in (1e-6,1e-10):
            t = sqrt(eps)
            base = [pi/2]*5+[0.]*6
            for i,j in combinations(range(5),2):
                x,y = base.copy(),base.copy()
                x[i] += t
                y[i] += t
                x[j] += t
                y[j] -= t
                for a,b in combinations(range(len(x)),2):
                    u,v = pair(x[a]-x[b]),pair(y[a]-y[b])
                    if (a,b)==(i,j):
                        self.assertGreater(abs(u-v),t/10)
                    else:
                        self.assertAlmostEqual(u,v,places=14)
                    if b>=5:
                        self.assertLessEqual(abs(u-pair(base[a]-base[b])),eps)
