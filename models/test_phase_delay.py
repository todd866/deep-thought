"""Replay both the successful decisions and the indistinguishable histories."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_delay import ambiguous, command, deadline, run
    from .phase_reset import A, B, C, candidates
else:
    from phase_delay import ambiguous, command, deadline, run
    from phase_reset import A, B, C, candidates


class DelayTests(unittest.TestCase):
    def test_table(self):
        for n in (2, 6):
            self.assertEqual([deadline(n, d) for d in range(1, 7)], [7, 7, 8, 9, 9, 9])
        for n in (4, 5, 7, 8, 9, 12):
            self.assertEqual([deadline(n, d) for d in range(1, 7)], [7, 7, 8, 8, 9, 9])
        with self.assertRaises(ValueError):
            deadline(3, 1)
        with self.assertRaises(ValueError):
            command(4, 4, 6, [0]*3)

    def test_decisions(self):
        for lag in range(1, 6):
            for n in (2, 4, 6, 9):
                for rule in (A, B, C):
                    for x in product((F(0), F(2, 7)), repeat=4):
                        y, p = run(rule, x, F(5, 17), n, lag)
                        self.assertEqual(len(y), deadline(n, lag))
                        self.assertEqual(candidates(y, p), (rule,))

    def test_lower_bounds(self):
        for lag in range(1, 8):
            for n in (2, 4, 6, 8, 9, 12):
                for salt in range(n):
                    def policy(t, visible):
                        self.assertEqual(len(visible), max(t-lag, 0))
                        return F((salt*t+sum(v.numerator for v in visible))%n, n)
                    y, p, cases = ambiguous(n, lag, policy)
                    self.assertEqual(len(y), deadline(n, lag)-1)
                    self.assertTrue({A, B} <= set(candidates(y, p)))
                    for rule, start, offset in cases:
                        seen = []
                        x = start
                        for t, pulse in enumerate(p, 1):
                            self.assertEqual(policy(t, seen[:max(0, t-lag)]), pulse)
                            a, b, c, d = x
                            x = (b, c, d, (a+b+rule[2]*c+d+pulse)%1)
                            seen.append((x[-1]+offset)%1)
                        self.assertEqual(tuple(seen), y)
