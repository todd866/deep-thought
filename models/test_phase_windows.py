"""Exact replay of common histories and repeated-window decisions."""
from fractions import Fraction as F
from random import Random
import unittest

if __package__:
    from .phase_windows import A, B, C, blocks, centered, collision, cost, decode, guaranteed, nine
else:
    from phase_windows import A, B, C, blocks, centered, collision, cost, decode, guaranteed, nine


def replay(pulses, rule, x, sensor, kicks, offset=0):
    y = []
    for p, e, k in zip(pulses, sensor, kicks, strict=True):
        a, b, c, d = x
        x = b, c, d, (a+b+rule[2]*c+rule[3]*d+p+k)%1
        y.append((x[-1]+offset+e)%1)
    return tuple(y)


class WindowTests(unittest.TestCase):
    def test_sharp_nine(self):
        rng = Random(421)
        for i in range(24):
            pulses = [F(rng.randrange(24), 24) for _ in range(9)]
            gap = abs(centered(3*pulses[7]))
            for eta, delta in [(gap/36, 0), (0, gap/11), (gap/72, gap/22)]:
                y, cases = collision(pulses, eta, delta)
                for case in cases:
                    self.assertEqual(replay(pulses, *case), y)
                    self.assertLessEqual(max(map(abs, case[2])), eta)
                    self.assertLessEqual(max(map(abs, case[3])), delta)
                self.assertTrue({A, C} <= decode(y, pulses, eta, delta))

    def test_slopes(self):
        for m in (8, 9, 10, 13, 20, 51):
            self.assertEqual([cost(i, m, 1, 0) for i in range(3)], [64, 108, 8*m+12])
            self.assertEqual([cost(i, m, 0, 1) for i in range(3)], [3*m+10, 3*m+16, 3*m+6])
            self.assertEqual(cost(2, m, 1, 0, False), 112)
            self.assertEqual(cost(2, m, 0, 1, False), 11*m)

    def test_replay(self):
        rng = Random(372)
        for p, m, eta, delta, alt in [(F(1, 2), None, F(1, 73), 0, False),
                                      (F(1, 18), 13, F(1, 54), 0, False),
                                      (F(1, 14), 40, 0, F(1, 16), True)]:
            if m:
                self.assertTrue(guaranteed(p, m, eta, delta, alt))
                pulses = blocks(p, m, alt)
            else:
                pulses = nine([0, p])
            for rule in (A, B, C):
                for _ in range(8):
                    x = tuple(F(rng.randrange(79), 79) for _ in range(4))
                    sensor = [rng.choice((eta, -eta)) for _ in pulses]
                    kicks = [rng.choice((delta, -delta)) for _ in pulses]
                    y = replay(pulses, rule, x, sensor, kicks, F(3, 19))
                    self.assertEqual(decode(y, pulses, eta, delta, m, alt), {rule})

    def test_cancel(self):
        p = F(1, 14)
        pulses = blocks(p, 30)
        for rule in (A, B, C):
            self.assertEqual(replay(pulses, rule, (0,)*4, [0]*len(pulses),
                                    [-x for x in pulses]), (0,)*len(pulses))
        self.assertFalse(guaranteed(p, 30, 0, p))
