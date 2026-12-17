import unittest
from math import pi,sqrt
from write_bound import simulate


class WriteBoundTests(unittest.TestCase):
    def test_slow_permutations(self):
        for side, expected in [(1,[0,-1,1]),(-1,[-1,1,0])]:
            for state,out in zip((-1,0,1),expected):
                label,peak,work,loss,end = simulate(4,state*sqrt(3),side)
                self.assertEqual(label,out)
                self.assertLess(peak,8/9)
                self.assertLess(work,4*4*(4*pi)/9)
                self.assertLess(abs(work-loss-end),1e-4)
                if state==0:
                    self.assertGreater(work,2/pi)

    def test_fast_failure(self):
        for side in (-1,1):
            label,_,work,loss,end = simulate(1024,side=side)
            self.assertEqual(label,0)
            self.assertLess(end,4)
            self.assertLess(abs(work-loss-end),1e-5)

    def test_resolution(self):
        for speed in (4,32,64):
            a,b = [simulate(speed,step=h) for h in (.002,.001)]
            self.assertEqual(a[0],b[0])
            self.assertLess(abs(a[2]-b[2]),.001)
