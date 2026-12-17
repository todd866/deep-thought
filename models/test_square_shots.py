from itertools import combinations
from math import pi, sqrt
from random import Random
import unittest
from models.square_shots import plans, estimate
from models.square_harmonics import pair


class Shots(unittest.TestCase):
    @unittest.skipUnless(hasattr(Random,"binomialvariate"),"requires Python 3.12+")
    def test_fresh_trials(self):
        rng = Random(127)
        n,delta = 26,.007
        for spread in (0.,.02,pi):
            x = [rng.choice((0.,pi/2))+rng.uniform(-spread,spread) for _ in range(n)]
            for rounds in (1,2,3):
                for plan in plans(n,delta,rounds):
                    costs = []
                    def wins(edges,m):
                        costs.append(m*len(edges))
                        return {(i,j):rng.binomialvariate(m,pair(x[i]-x[j])) for i,j in edges}
                    read = estimate(n,delta,rounds,wins,method=plan.method)
                    self.assertLessEqual(len(costs),rounds)
                    self.assertLessEqual(sum(costs),plan.budget)
                    for i,j in combinations(range(n),2):
                        self.assertLessEqual(abs(read(i,j)-pair(x[i]-x[j])),delta)

    def test_hybrid_rates(self):
        for n in range(3,25):
            k = round(n**(2/3))
            for t in (.1,.01,.001):
                base = [pi/2]*k+[0.]*(n-k)
                x,y = base.copy(),base.copy()
                x[0] += t
                x[1] += t
                y[0] += t
                y[1] -= t
                def h2(a,b):
                    return (sqrt(a)-sqrt(b))**2+(sqrt(1-a)-sqrt(1-b))**2
                def f(z):
                    return pair(z[i]-z[j])
                first = second = 0
                for i,j in combinations(range(n),2):
                    first += h2(f(base),f(y))
                    second += h2(f(x),f(y))
                    if (i,j)!=(0,1):
                        self.assertAlmostEqual(f(x),f(y),places=14)
                self.assertLessEqual(first/(n*(n-1)/2),30*k*t*t/n**2+20*t**4/n)
                self.assertLessEqual(second/(k*(k-1)/2),20*t*t/k**2)

    def test_invalid_counts(self):
        with self.assertRaises(ValueError):
            estimate(4,.005,1,lambda edges,m:{e:m+1 for e in edges})
