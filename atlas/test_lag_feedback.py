"""Check every feasible feedback path under bounded error using exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from unittest import TestCase


def score(xs,t):
    return sum(max(x-t,0) for x in xs)


def paths(xs, c=F(48), r=F(95,2), steps=5):
    if steps == 0:
        yield c
        return
    a,b = c-F(1,2), c+F(1,2)
    assert 0 <= a < b <= 96
    diff = score(xs,a)-score(xs,b)
    if diff+F(2,5) >= F(19,2):
        yield from paths(xs,c+r/2,r/2,steps-1)
    if diff-F(2,5) < F(19,2):
        yield from paths(xs,c-r/2,r/2,steps-1)


class TestFeedback(TestCase):
    def test_error_paths(self):
        for x in range(97):
            for xs in ([96]*9+[x]+[0]*9, [x]*19):
                out = list(paths(xs))
                self.assertTrue(out)
                self.assertTrue(all(abs(y-x) <= F(127,64) for y in out))

    def test_exact_collision(self):
        for grid in combinations(range(4,96,8),10):
            a = next(t for t in range(0,96,16)
                     if sum(t < z < t+16 for z in grid) < 2)
            b = a+16
            c = next((t for t in grid if a < t < b),a)
            u,v = F(9*b+c,10), F(9*a+c,10)
            first,second = [u]*10+[a]*9, [b]*9+[v]*10
            self.assertEqual(first[9]-second[9], F(72,5))
            self.assertTrue(all(score(first,t)==score(second,t) for t in grid))
