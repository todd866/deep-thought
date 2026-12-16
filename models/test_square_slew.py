"""Audit the actual continuous schedule separately from the minimax formula."""
from fractions import Fraction as F
from itertools import combinations
import unittest

if __package__:
    from .square_slew import bound, schedule, absolute, median
else:
    from square_slew import bound, schedule, absolute, median


class SlewTests(unittest.TestCase):
    def test_endpoints(self):
        self.assertEqual(bound(6),F(2,3))
        self.assertEqual(bound(9),F(47,72))
        self.assertEqual(bound(12),F(5,8))
        self.assertEqual(bound(24),F(9,16))
        for speed,w in ((5,1),(11,-2),(20,0)):
            with self.assertRaises(ValueError):
                schedule(speed,w)

    def test_actual_channels(self):
        for w in (-2,-1,1,3):
            for rate in (6,F(13,2),8,9,11,12,13,24,100):
                speed = abs(w)*rate
                pieces = schedule(speed,w)
                self.assertEqual(sum(t for t,_,_ in pieces),1)
                area = F(0)
                for (t,x,y),(_,u,_) in zip(pieces,pieces[1:]+pieces[:1]):
                    self.assertEqual(y,u)
                    self.assertEqual(min(max(a,b) for a,b in zip(x,y)),0)
                    self.assertEqual(max(min(a,b) for a,b in zip(x,y)),1)
                    self.assertLessEqual(max(abs(a-b) for a,b in zip(x,y)),speed*t)
                    area += x[0]*y[1]-x[1]*y[0]
                self.assertEqual(area,2*w)
                for i in range(3):
                    self.assertEqual(sum(t*(x[i]+y[i])/2 for t,x,y in pieces),F(1,2))
                for i,j in combinations(range(3),2):
                    m = median(pieces,i,j)
                    self.assertEqual(absolute(pieces,i,j,m),bound(speed,w))
