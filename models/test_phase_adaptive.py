"""Exact replay of the policy and of both frozen controls."""
from fractions import Fraction as F
from random import Random
import unittest

if __package__:
    from .phase_adaptive import CUT, LIMIT, decode, schedule, signal
    from .phase_cover import FACES, SHIFTS, collision
    from .test_phase_cover import LIFTS, run
else:
    from phase_adaptive import CUT, LIMIT, decode, schedule, signal
    from phase_cover import FACES, SHIFTS, collision
    from test_phase_cover import LIFTS, run


class AdaptiveTests(unittest.TestCase):
    def test_exceptional_lifts(self):
        for low in (True,False):
            point = [3*p for p in schedule(low)[6:9]]
            bad = [(i,s) for i in range(3) for s in SHIFTS[i]
                   if all(sum(a*(b-c) for a,b,c in zip(w,point,s)) < 2*LIMIT*w[-1]
                          for w in FACES[i])]
            self.assertEqual(bad, [(2,(1,1,0))] if low else [(1,(0,1,1))])

    def test_frozen_branches_fail(self):
        self.assertGreater(LIMIT,F(2,99))
        for low,i,s in [(True,2,(1,1,0)),(False,1,(0,1,1))]:
            y,cases = collision(schedule(low),i,s,F(4,99))
            self.assertNotEqual(signal(y[:6])>CUT,low)
            for case in cases:
                self.assertEqual(run(schedule(low),*case),y)
                actual = run(schedule(not low),*case)
                self.assertEqual(actual[:6],y[:6])
                self.assertEqual(decode(actual,F(2,99)),{case[0]})

    def test_endpoint_collision(self):
        pulses = schedule(True)
        y,cases = collision(pulses,0,(0,1,0),2*LIMIT)
        self.assertGreater(signal(y[:6]),CUT)
        for case in cases:
            self.assertLessEqual(max(map(abs,case[2])),LIMIT)
            self.assertEqual(run(pulses,*case),y)
        self.assertEqual(decode(y,LIMIT),{case[0] for case in cases})

    def test_noisy_replay(self):
        rng = Random(827)
        eta = LIMIT-F(1,10**9)
        for rule in LIFTS:
            for _ in range(40):
                x = tuple(F(rng.randrange(71),71) for _ in range(4))
                noise = tuple(rng.choice((-eta,eta)) for _ in range(10))
                prefix = run((0,)*6,rule,x,noise[:6],F(7,29))
                y = run(schedule(signal(prefix)>CUT),rule,x,noise,F(7,29))
                self.assertEqual(decode(y,eta),{rule})
