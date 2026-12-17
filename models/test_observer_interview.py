import unittest
from dataclasses import FrozenInstanceError
from fractions import Fraction

from models.observer_interview import Hidden, channel_success, fixed_schedule, identify, rounds


class ThresholdTests(unittest.TestCase):
    def test_adaptive_identifies_every_threshold_in_log_rounds(self):
        for n in (*range(1, 40), 1024):
            schedule = fixed_schedule(n)
            self.assertEqual(len(schedule), rounds(n))
            self.assertEqual(sorted(t for level in schedule for t in level), list(range(1, n)))
            lengths = []
            for x in range(n):
                hidden = Hidden(n, x)
                found, trace = identify(n, hidden.ask)
                self.assertEqual((found, hidden.x), (x, x))
                for level, (t, answer) in enumerate(trace):
                    self.assertIn(t, schedule[level])
                    self.assertEqual(answer, x >= t)
                lengths.append(len(trace))
            self.assertEqual(max(lengths), rounds(n))

    def test_n_minus_one_prompts_are_necessary(self):
        for n in range(2, 24):
            for t in range(1, n):
                alone = [s for s in range(1, n) if (t - 1 >= s) != (t >= s)]
                self.assertEqual(alone, [t])
                rest = [s for s in range(1, n) if s != t]
                replies = {tuple(x >= s for s in rest) for x in range(n)}
                self.assertLess(len(replies), n)

    def test_missing_is_not_silence(self):
        with self.assertRaises(ValueError):
            identify(2, lambda _: None)
        with self.assertRaises(ValueError):
            identify(0, lambda _: False)

    def test_oracle_is_inert(self):
        hidden = Hidden(5, 3)
        self.assertEqual([hidden.ask(t) for t in range(1, 5)], [True, True, True, False])
        with self.assertRaises(ValueError):
            hidden.ask(5)
        with self.assertRaises(FrozenInstanceError):
            hidden.x = 0


class OneUseTests(unittest.TestCase):
    def test_fixed_action_three_quarters_and_adaptive_certainty(self):
        strategies = [lambda c, a=a: a for a in (0, 1)] + [lambda c: c, lambda c: 1 - c]
        best = [max(channel_success(s, g) for g in (0, 1)) for s in strategies]
        self.assertEqual(best, [Fraction(3, 4)] * 2 + [Fraction(1), Fraction(1, 2)])
