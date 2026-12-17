"""Rational witnesses from stereographic coordinates on S³ and S¹."""
from fractions import Fraction as F
from itertools import product
import unittest


def lift(*v):
    r = sum(x*x for x in v)
    return tuple(F(2*x, 1+r) for x in v) + (F(1-r, 1+r),)


def hopf(p):
    a,b,c,d = p
    return 2*(a*c+b*d), 2*(b*c-a*d), a*a+b*b-c*c-d*d


def recover(record, reading, first):
    x,y,_ = record
    u,v = reading
    k = 2*(u*u+v*v)
    if first:
        return u,v,(x*u+y*v)/k,(x*v-y*u)/k
    return (x*u-y*v)/k,(x*v+y*u)/k,u,v


class Hopf(unittest.TestCase):
    def test_fibers(self):
        for xyz in product(range(-2, 3), repeat=3):
            p = lift(*xyz)
            a,b,c,d = p
            rec = hopf(p)
            self.assertEqual(sum(x*x for x in rec), 1)
            for t in range(-2, 3):
                u,v = lift(t)
                q = (u*a-v*b,v*a+u*b,u*c-v*d,v*c+u*d)
                self.assertEqual(hopf(q), rec)
                for noise in (-F(1,4), 0, F(1,4)):
                    first = rec[2]+noise >= 0
                    sl = slice(0,2) if first else slice(2,4)
                    power = sum(x*x for x in p[sl])
                    self.assertGreaterEqual(power, F(3,8))
                    self.assertEqual(recover(rec,q[sl],first), q)
                    diff = [(x-y)**2 for x,y in zip(p,q)]
                    self.assertEqual(sum(diff[sl]), power*sum(diff))

    def test_fixed_pair_fails_at_pole(self):
        p, q = (0,0,1,0), (0,0,-1,0)
        self.assertEqual((hopf(p),p[:2]), (hopf(q),q[:2]))
        self.assertNotEqual(p,q)


if __name__ == "__main__":
    unittest.main()
