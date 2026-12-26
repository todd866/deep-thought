import unittest
from fractions import Fraction as F
from itertools import product, islice
from atlas.fault_clock import (INITIAL, MORE, STAGE, TRIAL, PANEL, stage,
                               tick, trials, expected_hits)


class Clock(unittest.TestCase):
    def test_all_short_traces(self):
        for n in range(1, 5):
            for bits in product((False, True), repeat=3*n):
                for old in (False, True):
                    state = (old, 1)
                    for i, minus in enumerate(bits):
                        cue = (STAGE if not i else TRIAL if i % n == 0
                               else PANEL if i % 2 else MORE)
                        state = tick(state, cue, minus)
                        self.assertTrue(state[0])
                    hit = any(all(bits[i:i+n]) for i in range(0, 3*n, n))
                    self.assertEqual(tick(state, STAGE, False)[0], not hit)

    def test_stream(self):
        self.assertEqual(list(stage(1)), [STAGE, TRIAL, TRIAL])
        self.assertFalse(tick(INITIAL, STAGE, True)[0])
        self.assertEqual(list(islice(stage(2), 8)),
                         [STAGE, MORE, PANEL, MORE, TRIAL, MORE, PANEL, MORE])
        for j in (1, 2, 3):
            cues = list(stage(j))
            self.assertEqual(len(cues), j*j*trials(j))
            self.assertEqual(cues.count(MORE)*j, (j-1)*len(cues))
            self.assertEqual(cues.count(TRIAL)+1, trials(j))

    def test_hit_rates(self):
        boundary = [(F(2, 3), F(0)), (F(1, 3), F(3, 50))]
        success = [(F(1), F(1, 50))]
        for j in (1, 2, 10, 20, 40, 60):
            self.assertGreaterEqual(expected_hits(boundary, j), j*j)
        self.assertLess(expected_hits(success, 60), F(1, 1000000))
        with self.assertRaises(ValueError):
            trials(0)
