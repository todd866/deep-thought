from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from math import dist,pi,sqrt
from random import Random
from unittest import TestCase

from models.square_splay import gaps,lock_order,reverse,sources,step
from models.square_harmonics import pair


class SplayTest(TestCase):
    def test_threshold(self):
        for n in range(2,7):
            for w in combinations_with_replacement(range(5),n):
                # Integer units of half a jump give exact equality cases.
                feasible = any(all(a-b<2 for a,b in zip(p,p[1:]+p[:1]))
                               for p in permutations(w))
                ranks = lock_order([F(a,16*n) for a in w])
                self.assertEqual(ranks is not None,feasible)
        self.assertIsNone(lock_order([0,1/32,1/32,1/32]))

    def test_splay(self):
        rng = Random(607)
        for n in (2,3,5,9,24):
            x = sorted(rng.random() for _ in range(n))
            target = [sum(x)/n+pi*(i-(n-1)/2)/n for i in range(n)]
            def score(xx):
                return sum(pair(a-b) for a,b in permutations(xx,2))
            for _ in range(36):
                y = step(x,[0]*n)
                self.assertGreater(min(gaps(y)),0)
                self.assertLessEqual(dist(y,target),dist(x,target)/2+1e-13)
                self.assertGreaterEqual(score(y)+1e-10,score(x))
                x = y
            self.assertLess(dist(x,target),1e-9)

    def test_unequal(self):
        n = 8
        for scale in (.5,1,1.5):
            w = [-i*scale/(8*n) for i in range(n)]
            x = [pi*i/n for i in range(n)]
            for _ in range(55):
                x = step(x,w)
            if scale==.5:
                self.assertGreater(min(gaps(x)),0)
                for g,j in zip(gaps(x),sources(w)):
                    self.assertGreaterEqual(g+1e-12,j*32/sqrt(2))
                    self.assertLessEqual(g,32*j+1e-12)
            elif scale==1:
                self.assertLess(max(map(abs,gaps(x)[:-1])),1e-12)
            else:
                self.assertLess(min(gaps(x)),0)

    def test_inverse(self):
        rng = Random(8)
        for n in (2,4,9):
            w = [rng.uniform(-.2,.2) for _ in range(n)]
            for _ in range(5):
                x = [rng.uniform(-5,5) for _ in range(n)]
                self.assertLess(dist(reverse(step(x,w),w),x),1e-10)
                self.assertLess(dist(step(reverse(x,w),w),x),1e-10)

    def test_reversal_by_exchange(self):
        from models.square_splay import doubled
        w = [-i/64 for i in range(4)]
        state = ([0.,.2,.3,1.7],[.2,.1,-.1,.7])
        moved = doubled(state,w)
        restored = doubled(moved[::-1],w)[::-1]
        for original,actual in zip(state,restored):
            self.assertLess(dist(original,actual),1e-10)

    def test_refinement(self):
        for a in (0,.4,.9,1):
            def lock(n):
                w = [-a*(i+.5)/(8*n) for i in range(n)]
                x = [0.]*n
                for _ in range(42):
                    x = step(x,w)
                return x
            n = 8
            coarse = [x for x in lock(n) for _ in range(4)]
            fine = lock(4*n)
            self.assertLessEqual(dist(coarse,fine)/sqrt(4*n),
                                 4*(1-a)/(sqrt(12)*n)+1e-11)
