import itertools
import unittest
from fractions import Fraction as F

from atlas.reference_schedule import (
    expected_total, fixed_pair_best, forward_total, four_step_period_two,
    reference_schedule, three_phase, uniform_total,
)


class ReferenceScheduleTests(unittest.TestCase):
    def test_forward_words_for_each_start(self):
        for m in range(1, 6):
            for h in range(6):
                sch = reference_schedule(m, h)
                for tick in sch.ticks:
                    self.assertEqual(sorted(tick.p0), list(range(m)))
                    self.assertEqual(sorted(tick.p1), list(range(m)))
                for i in range(m):
                    p = [F(j == i) for j in range(m)]
                    score = sum(forward_total(sch, p, word)
                                for word in itertools.product((0, 1), repeat=h))
                    self.assertEqual(score, sch.values[i])
                    self.assertEqual(sch.scale, 2**h)

    def test_recurrence_independent_of_sort(self):
        for m in range(1, 11):
            v = [F(0)] * (m + 1)
            for h in range(12):
                for k in range(1, m + 1):
                    self.assertEqual(k * uniform_total(m, h, k), v[k])
                v = [max(d + (v[k+d] + v[k-d]) / 2
                         for d in range(min(k, m - k) + 1))
                     for k in range(m + 1)]

    def test_nonuniform_preparation(self):
        p = [F(1, 2), F(1, 3), F(1, 6)]
        self.assertEqual(expected_total(p, 2), F(1, 2))
        for h in range(7):
            sch = reference_schedule(3, h)
            score = sum(forward_total(sch, p, word)
                        for word in itertools.product((0, 1), repeat=h))
            self.assertEqual(score / 2**h, expected_total(p, h))
        with self.assertRaises(ValueError):
            expected_total(p[::-1], 2)

    def test_fixed_reader_controls(self):
        self.assertEqual(fixed_pair_best(3, 2, [1, 0, 0]), F(3, 2))
        self.assertEqual(uniform_total(3, 2, 1), F(3, 2))
        self.assertEqual(fixed_pair_best(4, 4, [1, 0, 0, 0]), F(9, 4))
        self.assertEqual(uniform_total(4, 4, 1), F(5, 2))

    def test_two_phase_ceiling(self):
        self.assertEqual(four_step_period_two(), (F(9, 4), 24**4))

    def test_three_phase_joint_permutation_and_actual_changes(self):
        phases = three_phase()
        joint = set(itertools.product(range(3), range(4)))

        def move(state, a):
            c, i = state
            tick = phases[c]
            return (c + 1) % 3, (tick.p1 if a else tick.p0)[i]

        for bit in (0, 1):
            self.assertEqual({move(z, bit) for z in joint}, joint)

        # Include the fifth sample. The observer must report changes.
        correct = [0] * 3
        for word in itertools.product((0, 1), repeat=5):
            for start in range(3):
                state = (start, 0)
                for a, b in zip(word, word[1:]):
                    state = move(state, a)
                    guess = (state[1] % 2) ^ b
                    correct[start] += guess == (a ^ b)
        self.assertEqual(correct, [104, 96, 96])
        self.assertEqual(F(correct[0], 128), F(13, 16))
        self.assertLess(sum(correct), 3 * correct[0])


if __name__ == "__main__":
    unittest.main()
