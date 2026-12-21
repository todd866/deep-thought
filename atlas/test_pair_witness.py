from fractions import Fraction as Q
import unittest
from atlas.check_pair_witness import certify


class PairWitness(unittest.TestCase):
    def test_fixed_rate_brackets(self):
        for q, f, g in [(5000,34207,-12844), (10000,50989,8660),
                        (20000,48175,7746), (40000,35947,-5119)]:
            lo, hi, a, b, c, d = certify(q)
            w = {5000:36580, 10000:55927, 20000:53847, 40000:40354}[q]
            self.assertTrue(Q(w,100000) < c <= d < Q(w+1,100000))
            self.assertTrue(Q(f,100000) < lo <= hi < Q(f+1,100000))
            self.assertTrue(Q(g,100000) < a <= b < Q(g+1,100000))
            self.assertGreater(a, hi - Q(1,2))
