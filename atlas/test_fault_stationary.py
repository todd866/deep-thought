import unittest
from fractions import Fraction as F
from itertools import chain, islice, product
from atlas.fault_clock import STAGE, MORE, HIT, stage, tick
from atlas.fault_stationary import periodic_waits, growing_wait, late_probability


class Stationary(unittest.TestCase):
    def test_all_small_periods(self):
        for n in range(1, 5):
            for word in product(range(4), repeat=n):
                waits = periodic_waits(word)
                for i in range(n):
                    w = waits[i, (False, HIT)]
                    if STAGE not in word:
                        self.assertIsNone(w)
                    else:
                        times = [k+1 for k in range(2*n) if word[(i+k)%n] == STAGE]
                        self.assertEqual(w, times[1])
                self.assertEqual(late_probability(word, 2*n), 0)

    def test_random_phase(self):
        word = (STAGE, MORE, MORE, MORE)
        for t in (0, 1, 2, 13, 500):
            self.assertEqual(late_probability(word, 6, t), F(1, 2))
        self.assertEqual(late_probability((MORE,), 0), 0)

    def test_growing(self):
        for j, offset in [(1, 0), (1, 2), (2, 0), (2, 573)]:
            stream = islice(chain(stage(j), stage(j+1), stage(j+2)), offset, None)
            states = {(False, HIT)}
            for k, cue in enumerate(stream, 1):
                states = {tick(s, cue, sign) for s in states for sign in (False, True)}
                if any(s[0] for s in states):
                    self.assertEqual(k, growing_wait(j, offset))
                    break
            else:
                self.fail("no change reachable")
        self.assertGreater(growing_wait(100, 1), 10**1000)
