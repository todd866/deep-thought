from fractions import Fraction as F
from math import exp, log, sin, tau
from random import Random
import unittest

from models.observer_random_phase import phases, plan, certify


class RandomPhase(unittest.TestCase):
    def test_budget(self):
        for m in range(12,513):
            d = 2*m-1
            bits,n,r,delta = plan(m)
            self.assertLessEqual(14*d*r*r,log(d))
            self.assertGreaterEqual(delta,F(1,3*4**(2*m)))
            log_failure = d*log(1+32/r)-n/max(48,4*exp(7*d*float(r*r)))
            self.assertLessEqual(log_failure, -20*log(2))
            self.assertEqual(bits,d+2)

    def test_full_schedule(self):
        bits,n,r,_ = plan(12)
        rng = Random(42)
        commands = list(phases(12,draw=rng.getrandbits))
        self.assertEqual(len(commands), n+2)
        self.assertEqual(commands[:2],[F(1,4),F(3,8)])
        d = bits-2
        cases = [[1]*d, [(-1)**j for j in range(d)]]
        cases.extend([[rng.choice((-1,1)) for _ in range(d)] for _ in range(8)])
        peaks = [0.0]*len(cases)
        for t in commands[2:]:
            self.assertTrue(F(1,8) <= t < F(3,8))
            self.assertEqual((t*2**(bits+2)).denominator,1)
            row = [sin(tau*((float(t)*2**j)%1)) for j in range(2,d+2)]
            for i,a in enumerate(cases):
                peaks[i] = max(peaks[i],abs(sum(x*y for x,y in zip(row,a)))/d)
        self.assertGreaterEqual(min(peaks),r/16)
        self.assertEqual(certify(12, commands[2:]), F(42056722049,4630511616000))
        self.assertEqual(certify(12, [F(1,4)]*3), 0)
