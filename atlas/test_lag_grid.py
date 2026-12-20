from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from unittest import TestCase


def readings(xs, steps):
    return [sum(max(x-i, 0) for x in xs) for i in range(steps+1)]


def locate(obs, k):
    return next((i for i, (a, b) in enumerate(zip(obs, obs[1:]))
                 if a-b < k + F(1, 2)), len(obs)-1)


class TestGrid(TestCase):
    def test_noise_extremes(self):
        for xs in combinations_with_replacement([F(i, 3) for i in range(13)], 3):
            curve = readings(xs, 4)
            for noise in product((-F(249,1000), F(249,1000)), repeat=5):
                obs = [a+b for a,b in zip(curve, noise)]
                for k, x in enumerate(reversed(xs)):
                    self.assertLessEqual(abs(locate(obs,k)-x), 1)

    def test_indistinguishable_medians(self):
        for n in [1, 2, 5, 9, 99]:
            b = F(1,n+1)
            u = [2-b]*(n+1) + [0]*n
            v = [2]*n + [b]*(n+1)
            self.assertEqual(readings(u,4), readings(v,4))
            self.assertEqual((u[n]-v[n])/2, 1-b)

    def test_quarter_spacing(self):
        u = [21]*4 + [0]*3
        v = [24]*3 + [3]*4
        obs = [84,50,22,0]
        for xs in (u,v):
            clean = [sum(max(x-t,0) for x in xs) for t in range(0,25,8)]
            self.assertEqual(max(abs(x-y) for x,y in zip(clean,obs)), 2)
        self.assertGreater(u[3]-v[3], 2*8)
