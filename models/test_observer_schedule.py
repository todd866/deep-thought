from collections import defaultdict
from fractions import Fraction as F
import unittest

from models.observer_schedule import commands, step, guess


def fire(x, r, p):
    return (1-p)*min(1, F(r+x, 2*r))


class Schedule(unittest.TestCase):
    def test_block_machine(self):
        for x in (1,2,3):
            for p in (F(0), F(1,100), F(2,3)):
                law = {0:F(1)}
                for k in (1,2,3):
                    for cmd in commands(k):
                        q = fire(x,cmd[0],p)
                        out = defaultdict(F)
                        for s,w in law.items():
                            for fired,prob in ((True,q),(False,1-q)):
                                out[step(s,cmd,fired)] += w*prob
                        law = out
                    self.assertEqual(sum(law.values()),1)
                    self.assertTrue(set(law) <= set(range(4)))
                    for bit,r in enumerate((9,4)):
                        a = (fire(x,1,p)*fire(x,r,p))**k
                        b = fire(x,3,p)**(2*k)
                        good,bad = (b,a) if x > bit+1 else (a,b)
                        self.assertLessEqual(bad, F(25,27)**k*good)
                        error = sum(w for s,w in law.items() if (s>>bit)&1 != (x > bit+1))
                        self.assertLessEqual(error, F(25,27)**k+(1-good)**(k**k))

    def test_readout(self):
        for s in range(8):
            self.assertEqual(guess(s), 1+(s&3).bit_count())
