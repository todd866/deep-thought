"""Exact-arithmetic checks of moving frames and isolated scalar probes."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase


def score(xs,t):
    return sum(max(x-t,0) for x in xs)


def walk(history, c=F(48), r=F(95,2)):
    if not history:
        yield c
        return
    a,b = c-F(1,2),c+F(1,2)
    assert 0 <= a < b <= 96
    diff = score(history[0],a)-score(history[0],b)
    for direction in (1,-1):
        if (diff+direction*F(2,5) >= F(19,2)) == (direction == 1):
            new = max(F(1,2),min(F(191,2),c+direction*r/2))
            yield from walk(history[1:],new,r/2+5)


class TestTracking(TestCase):
    def test_async(self):
        for n in (1,2,9,17):
            for i in range(301):
                t = F(i,3)
                high = [F(96*n,n+1)]*(n+1)+[0]*n
                low = [96-F(min(t,96),n)]*n+[0]*(n+1)
                self.assertEqual(score(low,t),score(high,t))
                self.assertEqual(high[n]-low[n],F(96*n,n+1))

    def test_turnover(self):
        for start in (0,12,48,69,96):
            for moves in product((-5,0,5),repeat=4):
                x = start
                history = []
                for i,move in enumerate((0,)+moves):
                    x = max(0,min(96,x+move))
                    history.append([96]*9+[x]+[0]*9 if i%2 else [x]*19)
                estimates = list(walk(history))
                self.assertTrue(estimates)
                for y in estimates:
                    self.assertLessEqual(abs(y-x),F(427,64))
