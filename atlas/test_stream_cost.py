from itertools import product
from math import exp, log, pi, cos
import unittest
from atlas.reset_ledger import joint
from atlas.stream_cost import A, S, gated, lower, radius, witness
from atlas.stream_reader import retention


class StreamCost(unittest.TestCase):
    def test_supporting_line(self):
        for n in (3, 4, 10, 64, 1024, 10**6):
            r = radius(n)
            for i in range(2501):
                h = i/100
                q = exp(-S*(n-1)*exp(-2*h))
                self.assertLessEqual(r*q, h+r*exp(-S*(n-1))+1e-12)

    def test_gated_ledger(self):
        for n, w, target in ((3,4,.2), (3,8,.5), (4,6,.3)):
            k, contrast, cost = gated(n,target,w)
            def step(i,s,d):
                if i == 0 and d >= k:
                    return w
                return w if s == w else (s+d)%w
            words = {x:w**(-n) for x in product(range(w),repeat=n)}
            loss, reset = joint(words,step)
            self.assertAlmostEqual(loss,0.)
            self.assertAlmostEqual(reset,cost)
            gain = 0.
            for x,mass in words.items():
                s = 0
                for i,d in enumerate(x):
                    s = step(i,s,d)
                g = 1 if s < w//2 else -1
                u = -pi/2+(sum(x)+.5)*2*pi/w
                gain += mass*g*cos(u)*retention(w)**n
            self.assertAlmostEqual(gain,contrast)
            self.assertLessEqual(lower(n,target),cost)

    def test_bounds(self):
        for n in (3, 64, 1024, 10**6):
            for target in (.1,.2,.4,.602879):
                w,k,c,cost = witness(n,target)
                self.assertGreaterEqual(c,target)
                self.assertGreaterEqual(cost,lower(n,target))
                self.assertLessEqual(k,w)
        self.assertGreater(lower(64,.602879),4.90)
        self.assertLess(witness(64,.602879)[-1],5.46)
