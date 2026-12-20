"""The local side observation attains full-input discrimination accuracy."""
from fractions import Fraction
from itertools import product
from unittest import TestCase

from atlas.test_slip_order import CELLS, emit, weight


class SideBitTest(TestCase):
    def test_flag_without_using_hidden_state(self):
        reset4 = {cell for cell in CELLS if emit(0, cell) == 4}
        self.assertEqual(reset4, {(3,2), (3,3), (4,2)})
        for z in CELLS:
            for state in (0, 1):
                mismatch = (z in reset4) != (emit(state, z) == 4)
                self.assertEqual(mismatch, state == 1 and z in {(4,2),(4,3)})

    def test_same_noise_law(self):
        for n in (1, 2):
            total = missed = 0
            for inputs in product(CELLS, repeat=2*n):
                w = weight(inputs)
                z = inputs[n]
                total += w
                missed += w*(emit(0,z) == emit(1,z))
            self.assertEqual(total, 625**n*(16**n+1))
            self.assertEqual(Fraction(missed,total), Fraction(23,25))

    def test_all_small_tapes(self):
        for t in range(4):
            hits = 0
            for tape in product(CELLS, repeat=t):
                flag = tuple(emit(0,z) == 4 for z in tape)
                response = [tuple(emit(s,z) for z in tape) for s in (0,1)]
                guesses = [tuple(y == 4 for y in r) != flag for r in response]
                score = int(not guesses[0]) + int(guesses[1])
                self.assertEqual(score, 1 + (response[0] != response[1]))
                hits += score
            self.assertEqual(hits, 2*25**t - 23**t)

    def test_threshold(self):
        for t in range(30):
            success = 1 - Fraction(23,25)**t/2
            self.assertEqual(success >= Fraction(3,4), t >= 9)
