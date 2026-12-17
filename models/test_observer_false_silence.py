from fractions import Fraction as F
import unittest

from models.observer_false_silence import counter, count_accuracy
from models.observer_horizon import counter_error


class FalseSilence(unittest.TestCase):
    def test_flow(self):
        for p in (F(0), F(1,100), F(1,2), F(1)):
            rows = [[F(1), F(0), F(0)] for _ in range(3)]
            for n in range(24):
                self.assertEqual(counter(n,p), sum(row[2-i] for i,row in enumerate(rows))/3)
                if p == 0:
                    self.assertEqual(counter(n,p), 1-counter_error(n))
                for i,(z,o,m) in enumerate(rows):
                    f = (1-p)*(4+i)/6
                    g = (1-p)*(F(3,4) if i == 0 else 1)
                    rows[i] = [z*f, z*(1-f)+o*g, m+o*(1-g)]

    def test_reversal(self):
        p = F(1,100)
        self.assertGreater(counter(15,p), count_accuracy(15,p))
        self.assertLess(counter(500,p), F(34,100))
        self.assertGreater(count_accuracy(500,p), F(99999,100000))
