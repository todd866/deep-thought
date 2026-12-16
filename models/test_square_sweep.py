"""Exact integral checks for a winding transition localized in two phases."""
from fractions import Fraction as F
import unittest

if __package__:
    from .square_sweep import lower,mean_loss,peak,rate,segments,slice_loss
else:
    from square_sweep import lower,mean_loss,peak,rate,segments,slice_loss


class SweepTests(unittest.TestCase):
    def test_continuity_speed_privacy(self):
        for L in (24,36,60):
            for j in range(13):
                t = F(j,12)
                pieces = list(segments(L,t))
                self.assertEqual(sum(h for h,_,_ in pieces),1)
                for (width,x,y),(_,next_x,_) in zip(pieces,pieces[1:]+pieces[:1]):
                    self.assertEqual(y,next_x)
                    self.assertLessEqual(max(abs(a-b) for a,b in zip(x,y)),width*rate(L))
                for i in range(3):
                    self.assertEqual(sum(h*(x[i]+y[i])/2 for h,x,y in pieces),F(1,2))
                q = min(t,1-t)
                self.assertEqual(slice_loss(L,t),(6*q-2*q*q)/(9*rate(L)))

    def test_endpoint_windings(self):
        for t,w in ((0,2),(1,0)):
            pieces = list(segments(24,F(t)))
            self.assertEqual(sum(x[0]*y[1]-x[1]*y[0] for _,x,y in pieces),2*w)
            self.assertEqual(slice_loss(24,t),0)

    def test_peak(self):
        for L in (24,32,48,96):
            b = rate(L)
            for s in (0,F(1,2)/b,1/b,F(1,4),F(1,2),F(1,2)+1/b):
                actual = mean_loss(L,s)
                self.assertLessEqual(actual,peak(L))
                if 1/b<=s<=F(1,2):
                    self.assertEqual(actual,peak(L))
                if s in (0,F(1,2)+1/b):
                    self.assertEqual(actual,0)
            self.assertLess(peak(L),F(1,18*L))
            self.assertLess(lower(L),peak(L))
        self.assertEqual(peak(48),F(1,1944))
