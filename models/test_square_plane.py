"""Exact primal and enclosing-ball certificates in the Gram metric."""
from fractions import Fraction as F
from itertools import combinations
from unittest import TestCase

from models.square_backward import corners


def dot(x, y, r):
    return (1-r)*sum(a*b for a,b in zip(x,y)) + r*sum(x)*sum(y)


def difference(x, y):
    return tuple(a-b for a,b in zip(x,y))


class PlaneTest(TestCase):
    def test_tilt(self):
        for parity in (-1,1):
            words = sorted(corners(parity), key=lambda w: -abs(sum(w)))
            for i in range(-50,101):
                r = F(i,100)
                base, height = 8*(1-r)/3, 16*(1+2*r)/3
                q = (height-base)/(2*height) if height > base else F(0)
                self.assertEqual(q > 0, r > F(-1,5))
                weights = [q] + [(1-q)/3]*3
                center = tuple(sum(p*a for p,a in zip(weights,col)) for col in zip(*words))
                radius2 = base if not q else 3*(1+r)**2/(1+2*r)
                for p,w in zip(weights,words):
                    v = difference(w,center)
                    self.assertLessEqual(dot(v,v,r),radius2)
                    if p:
                        self.assertEqual(dot(v,v,r),radius2)
                ds = [difference(a,b) for a,b in combinations(words,2)]
                self.assertEqual(max(dot(d,d,r) for d in ds)/4, 2+2*abs(r))
                low = min(1+2*r,1-r)
                self.assertLessEqual(radius2,4-low)
                self.assertGreaterEqual(radius2,4*(1-low/(3 if r<=0 else 2)))
                self.assertEqual(radius2 == 4, i in (-50,100))

    def test_asymmetric_plane(self):
        # 3 e1 + 4 e2 - 5 b3 = 0. Omit (++-) and use its opposite target as center.
        axes = ((1,0),(0,1),(F(3,5),F(4,5)))
        for j in range(2):
            self.assertEqual(sum(a*v[j] for a,v in zip((3,4,-5),axes)),0)
        for v in axes:
            self.assertEqual(sum(t*t for t in v),1)
