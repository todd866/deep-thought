"""Compare uniform clocks with phase labels that switch at the pulse window."""
import unittest
from math import lcm
from atlas.test_overlap_clock import family, layer


def grouped(states, label):
    result = {}
    for t,values in enumerate(states[:-1]):
        result.setdefault(label(t),set()).update(values)
    return result


class LapCue(unittest.TestCase):
    def test_no_phase(self):
        for w in range(1,33):
            for p in (*range(2*w,3*w+1),4*w+1,5*w+3,8*w):
                n = min(p+w,2*(p-w))
                u = tuple(range(1,p)) + (0,) + tuple(range(p,n))
                v = tuple(range(p-w)) + tuple(range(p-w+1,n)) + (p-w,)
                for perm in (u,v):
                    self.assertEqual(sorted(perm),list(range(n)))
                a = layer(u,v,w,p,{0})
                b = layer(u,v,w,p,a[-1])
                self.assertEqual(a[-1],{p-w})
                self.assertEqual(set.union(*a[:-1]),set(range(p-w)))
                self.assertEqual(set.union(*b[:-1]),set(range(p-w,n)))

    def test_switch(self):
        for k in range(1,11):
            q = 2*k+1
            w = k*(q+1)
            p = 420**2 if k == 1 else (2*w//q+5)*q
            def label(t):
                return t%(q+1) if t < 2*w else q+1+(t-w)%q
            u,v = family(q+1)
            a = layer(u,v,w,p,{0})
            b = layer(u,v,w,p,a[-1])
            first,second = grouped(a,label),grouped(b,label)
            self.assertEqual(len(first),2*q+1)
            self.assertTrue(all(first[t].isdisjoint(second[t]) for t in first))
            if k == 1:
                for d in range(1,p):
                    if p%d == 0:
                        period = lcm(d,q)
                        self.assertLess(period,p)
                        j = min(period-1,w-1)
                        self.assertTrue(a[p+j-period] & b[j])

    def test_product_alone_insufficient(self):
        w,p,d = 4,420**2,420**2//2
        self.assertGreater(d*4,p)
        self.assertTrue(all(lcm(d,r)<p for r in range(1,5)))


if __name__ == '__main__':
    unittest.main()
