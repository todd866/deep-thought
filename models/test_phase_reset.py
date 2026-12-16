"""Blind starts, adversarial offsets, and constructive lower bounds."""
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

if __package__:
    from .phase_reset import A, B, C, candidates, command, dot, fixed, trial
else:
    from phase_reset import A, B, C, candidates, command, dot, fixed, trial


def realize(rule, first, pulses):
    """Invert the first four commanded shifts."""
    x = tuple(first)
    for p in reversed(pulses[:4]):
        x = ((x[3]-p-dot(rule[1:], x[:3]))%1,)+x[:3]
    out = []
    for p in pulses:
        x = x[1:]+((dot(rule, x)+p)%1,)
        out.append(x[-1])
    return tuple(out)


class ResetTests(unittest.TestCase):
    def test_unknown_start(self):
        for rule in (A, B, C):
            for seed in product((F(0), F(1, 3), F(1, 7)), repeat=4):
                for feedback in (True, False):
                    readings, pulses = trial(rule, seed, F(5, 13), 2, feedback)
                    self.assertEqual(candidates(readings, pulses), (rule,))

    def test_feedback_lower_bound(self):
        for n in (2, 4, 6, 9):
            first = (F(1, 5), F(1, 4), F(0), F(0))
            pulses = [command(n, first[:i]) for i in range(5)]
            y5 = (sum(first)+pulses[4])%1
            pulses.append(command(n, first+(y5,)))
            self.assertEqual(realize(A, first, pulses), realize(B, first, pulses))

    def test_fixed_lower_bound(self):
        for pulses in product((F(0), F(1, 2)), repeat=8):
            first = ((pulses[5]-pulses[4])%1, (-pulses[5])%1, F(0), F(0))
            a = realize(A, first, pulses)
            self.assertEqual(a, realize(B, first, pulses))
            self.assertEqual(a[2:6], (0,)*4)

    def test_bounded_errors(self):
        rng = Random(516)
        eta, delta = F(1, 200), F(1, 160)
        self.assertLess(40*eta+7*delta, F(1, 4))
        for n in (2, 4, 5, 6, 8, 9, 17):
            for rule in (A, B, C):
                for _ in range(15):
                    x = [F(rng.randrange(113), 113) for _ in range(4)]
                    err = [rng.choice((-eta, eta)) for _ in range(7)]
                    jitter = [rng.choice((-delta, delta)) for _ in range(7)]
                    readings, pulses = trial(rule, x, F(7, 23), n, True, err, jitter)
                    self.assertEqual(candidates(readings, pulses, eta, delta), (rule,))

    def test_blind_menu(self):
        for n in (1, 3):
            with self.assertRaises(ValueError):
                fixed(n)
            with self.assertRaises(ValueError):
                command(n, [])
