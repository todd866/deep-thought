from cmath import exp
from itertools import product
from math import pi, sin
import unittest
from atlas.suffix_loss import limits, cyclic, score, mean_support


class Suffix(unittest.TestCase):
    def test_cut(self):
        self.assertEqual(limits(1,2),(.25,.25))
        for d in (1,2,4,13):
            self.assertEqual(limits(d,1),(1/(2*d),)*2)
            for m in (2,4,8):
                low,high = limits(d,m)
                self.assertLessEqual(low,high)
                self.assertLess(high,1/(2*d))

    def test_sharp_step(self):
        for w in (3,5,9):
            ideal = sin(pi/w)/(pi/w)
            polygon = [exp(2j*pi*j/w) for j in range(w)]
            self.assertAlmostEqual(mean_support(polygon,12000),ideal,places=6)
            polygon[0] = 0j
            self.assertLess(mean_support(polygon,12000),ideal)

    def test_cyclic_chord(self):
        for w in (3,4,9):
            for m in (1,2,3):
                benchmark = cyclic(w,m)
                self.assertAlmostEqual(score(w,[pi/w]*m),benchmark)
                for xs in product((-.8,0.,pi/w,1.01), repeat=m):
                    self.assertGreaterEqual(score(w,xs)+1e-13,benchmark)

    def test_nearest_accumulates_bias(self):
        def nearest(a,w):
            return [(round(a*w/(2*pi)),1.)]
        self.assertLess(score(3,[.99*pi/3]*2,nearest),0)
        self.assertAlmostEqual(cyclic(3,2),.25)
