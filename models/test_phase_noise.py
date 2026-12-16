"""Check the sharp threshold with physical replays of indistinguishable records."""
from fractions import Fraction as F
from math import gcd
from random import Random
import unittest

if __package__:
    from .phase_noise import (A, B, C, PAIRS, bound, centered, command, common_record,
                              decode, margins)
else:
    from phase_noise import (A, B, C, PAIRS, bound, centered, command, common_record,
                            decode, margins)


def replay(policy, rule, x, offset, sensor, kicks):
    y, pulses = [], []
    for t in range(1, 9):
        p = policy(t, tuple(y[:max(0, t-4)]))
        pulses.append(p)
        a, b, c, d = x
        next_phase = a+b+rule[2]*c+rule[3]*d+p+kicks[t-1]
        x = (b, c, d, next_phase%1)
        y.append((next_phase+offset+sensor[t-1])%1)
    return tuple(y), tuple(pulses)


class NoiseTests(unittest.TestCase):
    def test_weights(self):
        for (r, u, s, v), (a, b) in zip(PAIRS, [(54, 21), (34, 14), (48, 15)]):
            self.assertEqual(bound(r, u, 1, 0)+bound(s, v, 1, 0), a)
            self.assertEqual(bound(r, u, 0, 1)+bound(s, v, 0, 1), b)

    def test_geometry(self):
        for n in range(1, 31):
            menu = tuple(F(j, n) for j in range(n))
            k = n//gcd(n, 6)
            radius, center = margins(menu)
            self.assertEqual(radius, F(k-1, 2*k))
            self.assertEqual(max(abs(centered(center-6*p)) for p in menu), radius)
        self.assertEqual(margins([0, F(1, 4)])[0], F(1, 4))
        self.assertEqual(margins([0, F(1, 2)])[0], 0)

    def test_indistinguishable(self):
        for menu in [(0, F(1, 4)), (0, F(1, 2)), (0, F(1, 17), F(3, 19)),
                     tuple(F(i, 7) for i in range(7))]:
            radius, _ = margins(menu)
            for salt in range(len(menu)+1):
                def policy(t, visible):
                    if salt == len(menu):
                        return command(menu, t, visible)
                    j = salt+t+sum(x.numerator for x in visible)
                    return menu[j%len(menu)]
                for eta, delta in [(radius/54, 0), (0, radius/21),
                                   (radius/108, radius/42), (radius/40, radius/30)]:
                    y, p, cases = common_record(menu, policy, eta, delta)
                    self.assertTrue({A, B} <= decode(y, p, eta, delta))
                    for case in cases:
                        self.assertLessEqual(max(map(abs, case[3])), eta)
                        self.assertLessEqual(max(map(abs, case[4])), delta)
                        self.assertEqual(replay(policy, *case), (y, p))

    def test_below_threshold(self):
        rng = Random(913)
        for menu in [(0, F(1, 4)), (0, F(1, 17), F(3, 19)), (0, F(1, 9), F(2, 9))]:
            radius, center = margins(menu)
            eta, delta = radius*F(499, 54000), radius/42
            def policy(t, visible):
                return command(menu, t, visible)
            with self.assertRaises(ValueError):
                common_record(menu, policy, eta, delta)
            for rule in (A, B, C):
                for _ in range(32):
                    x = tuple(F(rng.randrange(73), 73) for _ in range(4))
                    sensor = [rng.choice((eta, -eta)) for _ in range(8)]
                    kicks = [rng.choice((delta, -delta)) for _ in range(8)]
                    y, p = replay(policy, rule, x, center, sensor, kicks)
                    self.assertEqual(decode(y, p, eta, delta), {rule})
