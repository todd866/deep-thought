"""Occupancy words: phase decoding, sharp prefixes, and raw relay packets."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path
from atlas.test_pulse_relay import compare_ends, relay_step
from atlas.test_pulse_train import complement
from atlas.wire_clock import phase_eight, recover_slots


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def phase_minima(word):
    least = min(rotations(word))
    return frozenset((-i) % 8 for i, rotation in enumerate(rotations(word))
                     if rotation == least)


def relay_window(depth, marks, extra):
    width = 4 * (2 * depth + 3)
    radius = (depth + 1) // 2
    states = orbit(path(depth), (0,) * (depth + 1), len(marks) + extra + 1)
    rows = [[None] * width, [None] * width]
    observed = []
    for n, bit in enumerate(tuple(marks) + (0,) * extra):
        state = states[n]
        near = (state[0][0], state[1][0])
        far = (state[0][-1], state[1][-1])
        if bit:
            near = complement(near)
        rows = relay_step(rows, (near, far))
        observed.append((rows[0][radius - 1], rows[1][radius - 1]))
    return width, observed


class PulseOccupancyTests(unittest.TestCase):
    def check_word(self, word):
        phase = phase_eight(word)
        for offset, other in enumerate(rotations(word)):
            expected = (phase+offset) % 8
            self.assertEqual(phase_minima(other), {expected})
            self.assertEqual(phase_eight(other), expected)

    def test_all_four_slot_words(self):
        tested = 0
        for pairs in product(((1, 0), (1, 1), (0, 1)), repeat=4):
            a, b = zip(*pairs)
            if all(a+b):
                continue
            self.check_word(a+b)
            tested += 1
        self.assertEqual(tested, 80)

    def test_ties_in_a_shorter_period(self):
        for repeats in (3, 5, 7):
            word = (0, 1, 1, 1, 1, 1, 1, 1) * repeats
            self.assertEqual(rotations(word).count(word), repeats)
            self.check_word(word)

    def test_invalid_or_constant(self):
        for bad in ((), (0, 1, 1), (1,)*8, (0, 1)*4, (0, 1)*3, (2, 1)*4):
            with self.assertRaises(ValueError):
                phase_eight(bad)
        self.assertEqual(recover_slots((1,)*8), (1,)*4)

    def test_short_window_merges_consecutive_phases(self):
        for n in (4, 12, 20, 28):
            single = (0,) + (1,)*(2*n-1)
            late = single[1:] + single[:1]
            both = (0,) + (1,)*(2*n-2) + (0,)
            # The first two equalities force any shorter-window reader to
            # give the same value twice in succession on the single vacancy.
            self.assertEqual(single[:-1], both[:-1])
            self.assertEqual(late[1:], both[1:])
            self.assertNotEqual(phase_eight(single), phase_eight(late))
            self.assertNotEqual(recover_slots(single), recover_slots(both))

    def test_actual_packets_and_memory(self):
        for depth in range(1, 5):
            n = 4*(2*depth+3)
            r = (depth+1)//2
            marks = tuple((t*7+t//3) % 11 < 4 for t in range(2*n))
            _, packets = relay_window(depth, marks, 4*n)
            start = 2*n+r-1
            observed = tuple(int(left is not None) for left, _ in packets[start:])
            self.assertEqual(observed[2*n:], observed[:-2*n])
            word = observed[:2*n]
            memory = tuple((marks[t]-marks[n+t]) % 3 for t in reversed(range(n)))
            self.assertEqual(recover_slots(word), memory)
            self.check_word(word)

    def test_clock_and_operation_can_be_separated(self):
        for depth in (1, 2, 3, 8):
            n = 4*(2*depth+3)
            start = 2*n + (depth+1)//2 - 1
            for trit in (1, 2):
                train = (int(trit == 1),)*n + (int(trit == 2),)*n
                _, packets = relay_window(depth, train, 3*n)
                playback = packets[start:start+2*n]
                word = tuple(int(a is not None) for a, _ in playback)
                operations = tuple(compare_ends(a, b) for a, b in playback)
                self.assertEqual(recover_slots(word), (trit,)*n)
                if trit == 1:
                    self.assertTrue(all(word))
                    self.assertEqual(sum(operations), -2 if depth == 1 else -6)
                else:
                    self.assertEqual(word, (0,)*n + (1,)*n)
                    self.assertEqual(operations, (0,)*(2*n))
                    self.assertEqual(phase_eight(word[1:]+word[:1]),
                                     (phase_eight(word)+1) % 8)

    def test_without_alignment_one_lap_ambiguity(self):
        # Moving by one full lap of the wire swaps the two observations.
        word = (0, 1, 1, 1, 1, 1, 1, 1)
        shifted = word[4:] + word[:4]
        self.assertNotEqual(recover_slots(word), recover_slots(shifted))
        self.assertEqual(phase_eight(shifted), (phase_eight(word)+4) % 8)


if __name__ == "__main__":
    unittest.main()
