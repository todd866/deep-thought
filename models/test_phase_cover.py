"""Sharp ten-tick threshold, independent upper-bound check and replays."""
from fractions import Fraction as F
from random import Random
import unittest

if __package__:
    from .phase_cover import (OPTIMAL, RADIUS, SHIFTS, collision, decode, margin,
                              schedule, uncovered)
    from .phase_cover_check import partition
    from .phase_sign import LIFTS
else:
    from phase_cover import (OPTIMAL, RADIUS, SHIFTS, collision, decode, margin,
                             schedule, uncovered)
    from phase_cover_check import partition
    from phase_sign import LIFTS


def run(pulses, rule, x, noise, offset=0):
    seen = []
    for p,e in zip(pulses,noise,strict=True):
        a,b,c,d = x
        x = b,c,d,(a+b+c*rule[2]+d*rule[3]+p)%1
        seen.append((x[-1]+e+offset)%1)
    return tuple(seen)


class CoverTests(unittest.TestCase):
    def test_threshold(self):
        self.assertEqual(margin(OPTIMAL), F(4,99))
        self.assertEqual(uncovered(RADIUS), [])
        self.assertTrue(uncovered(RADIUS-F(1,100000)))
        self.assertEqual(partition(), 67)

    def test_optimal_schedule(self):
        rng = Random(917)
        eta = F(2,99)-F(1,10**8)
        for rule in LIFTS:
            for _ in range(15):
                x = tuple(F(rng.randrange(53),53) for _ in range(4))
                noise = [rng.choice((-eta,eta)) for _ in range(10)]
                y = run(schedule(),rule,x,noise,F(7,29))
                self.assertEqual(decode(y,eta), {rule})

    def test_all_pairs_at_boundary(self):
        for i,shift in enumerate([(0,1,0),(0,1,1),(1,1,0)]):
            y,cases = collision(schedule(),i,shift)
            for case in cases:
                self.assertEqual(run(schedule(),*case),y)
                self.assertIn(case[0],decode(y,F(2,99)))

    def test_arbitrary_commands(self):
        rng = Random(171)
        for _ in range(24):
            p = [F(rng.randrange(71),71) for _ in range(10)]
            for i,shifts in enumerate(SHIFTS):
                for s in shifts:
                    try:
                        y,cases = collision(p,i,s)
                    except ValueError:
                        continue
                    for case in cases:
                        self.assertEqual(run(p,*case),y)
                        self.assertLessEqual(max(map(abs,case[2])),F(2,99))
                    break
                else:
                    continue
                break
            else:
                self.fail("no collision at the universal threshold")
