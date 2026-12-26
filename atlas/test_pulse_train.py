"""Finite train/relay checks with a reversible source and a delayed reader."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path
from atlas.test_pulse_ends import label
from atlas.test_pulse_relay import compare_ends, relay_step


def complement(pair):
    return tuple(None if x is None else 1 - x for x in pair)


def run_train(depth, marks, silent=0):
    width = 4 * (2 * depth + 3)
    radius = (depth + 1) // 2
    states = orbit(path(depth), (0,) * (depth + 1), width)[:-1]
    rows = [[None] * width, [None] * width]
    samples = []
    for n, bit in enumerate(tuple(marks) + (0,) * silent):
        state = states[n % width]
        near = (state[0][0], state[1][0])
        far = (state[0][-1], state[1][-1])
        if bit:
            near = complement(near)
        rows = relay_step(rows, (near, far))
        samples.append(compare_ends(rows[0][radius - 1], rows[1][radius - 1]))
    return width, rows, samples


class PulseTrainTests(unittest.TestCase):
    def test_three_identical_trains_reset_empty_loops(self):
        for depth in range(1, 6):
            width = 4 * (2 * depth + 3)
            trains = ((0,) * (2 * width), (1,) * (2 * width),
                      tuple(i & 1 for i in range(2 * width)),
                      tuple(i < width for i in range(2 * width)),
                      tuple((7*i + i//3) % 11 < 4 for i in range(2 * width)))
            for train in trains:
                _, rows, _ = run_train(depth, train * 3)
                self.assertEqual(rows, [[None] * width, [None] * width])

    def test_pair_encoding_at_the_reversed_slot(self):
        for depth in range(1, 5):
            width = 4 * (2 * depth + 3)
            states = orbit(path(depth), (0,) * (depth + 1), 2 * width)
            for t in range(width):
                original = (states[t][0][0], states[t][1][0])
                cases = {}
                for a, b in ((0, 0), (1, 0), (0, 1), (1, 1)):
                    marks = [0] * (2 * width)
                    marks[t], marks[t + width] = a, b
                    _, rows, _ = run_train(depth, marks)
                    cases[a, b] = (rows[0][width - 1 - t], rows[1][width - 1 - t])
                self.assertEqual(cases[0, 0], (None, None))
                self.assertEqual(cases[1, 1], (None, None))
                self.assertEqual(cases[0, 1], (original, None))
                self.assertEqual(cases[1, 0], (complement(original), None))

    def test_all_programs_and_counts(self):
        for depth in (1, 2):
            width = 4 * (2 * depth + 3)
            radius = (depth + 1) // 2
            phases = orbit(path(depth), (0,) * (depth+1), width)[:-1]
            active = [t for t, s in enumerate(phases) if label(s)]
            count = 2 if depth == 1 else 6
            self.assertEqual(len(active), count)
            schedules = set()
            for programme in product((-1, 0, 1), repeat=count):
                train = [0] * (2 * width)
                expected = [0] * (2 * width)
                for t, weight in zip(active, programme):
                    train[t] = int(weight == -1)
                    train[t+width] = int(weight == 0)
                    expected[t+radius-1] = weight
                _, _, samples = run_train(depth, train, 4 * width)
                following = samples[2*width:]
                self.assertEqual(following, expected * 2)
                schedules.add(tuple(following[:2*width]))
            self.assertEqual(len(schedules), 3**count)
            self.assertEqual({sum(s) for s in schedules}, set(range(-count, count+1)))

    def test_silent_slot_hides_real_memory(self):
        for depth in range(2, 7):
            width = 4 * (2*depth+3)
            a = [0] * (2*width)
            b = a.copy()
            b[1] = 1
            _, clean, ordinary = run_train(depth, a, 4*width)
            _, marked, perturbed = run_train(depth, b, 4*width)
            self.assertNotEqual(clean, marked)
            self.assertEqual(ordinary[2*width:], perturbed[2*width:])

    def test_rewriting_does_not_expose_silent_phases(self):
        depth = 3
        width = 4 * (2*depth+3)
        for index in range(width):
            programme = [0] * (2*width)
            programme[index] = 1
            a, b = [0] * (2*width), [0] * (2*width)
            b[1] = 1
            _, x, first = run_train(depth, a + programme, 2*width)
            _, y, second = run_train(depth, b + programme, 2*width)
            self.assertNotEqual(x, y)
            self.assertEqual(first[4*width:], second[4*width:])

    def test_one_pass_later_changes_action(self):
        width = 4 * (2*3+3)
        for first, second, result in ((0, 0, 6), (1, 0, 4), (0, 1, 5), (1, 1, 6)):
            train = [0] * (2*width)
            train[0], train[width] = first, second
            _, _, samples = run_train(3, train, 4*width)
            self.assertEqual(sum(samples[2*width:4*width]), result)
            self.assertEqual(sum(samples[4*width:]), result)


if __name__ == "__main__":
    unittest.main()
