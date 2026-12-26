"""Check the archive and enumerate small gates independently of its encoding."""

from itertools import permutations, product
import unittest

from atlas.repair_archive import capacity, step, wire_step
from atlas.wire_reversible import history


def gate_census(t, r):
    # Low bit = display. Every hidden register starts at index zero.
    schedules = [w for w in product((0, 1), repeat=t) if sum(w) <= r]
    good = echoes = 0
    for gate in permutations(range(2 * len(schedules))):
        outputs = []
        for word in schedules:
            state = 0
            for flip in word:
                state = gate[state ^ flip]
                if state & 1:
                    break
            else:
                outputs.append(gate[state] & 1)
                continue
            break
        else:
            good += 1
            echoes += outputs == [w[0] for w in schedules]
    return good, echoes


class RepairArchiveTest(unittest.TestCase):
    def test_prices(self):
        self.assertEqual([capacity(28, r) for r in (0, 1, 2, 3, 28)],
                         [1, 29, 407, 3683, 2**28])
        self.assertEqual(capacity(0, 2), 1)

    def test_full_permutation_and_histories(self):
        for t in range(1, 8):
            for r in range(t + 2):
                masks = [m for m in range(1 << t) if m.bit_count() <= r]
                self.assertEqual(len(masks), capacity(t, r))
                for m, flag in product(masks, (False, True)):
                    pair = step(t, r, flag, m)
                    self.assertIn(pair[1], masks)
                    self.assertEqual(step(t, r, *pair, reverse=True), (flag, m))
                for m in masks:
                    hidden = 0
                    for age in reversed(range(t)):
                        seen, hidden = step(t, r, bool(m & (1 << age)), hidden)
                        self.assertFalse(seen)
                    self.assertEqual(hidden, m)
                    self.assertEqual(step(t, r, False, hidden)[0], bool(m >> (t - 1)))

    def test_all_minimum_gates(self):
        self.assertEqual(gate_census(2, 1), (12, 12))
        self.assertEqual(gate_census(3, 1), (144, 144))

    def test_no_spare_budget(self):
        self.assertEqual(gate_census(1, 1), (4, 2))
        for flip in (False, True):
            def gate(bit, h):
                return h, not bit
            state = gate(flip, False)
            self.assertFalse(state[0])
            self.assertEqual(gate(*state)[0], not flip)

    def test_wire_inversion(self):
        for word, k in [((0, 1, 1, 1), 2), ((0, 1, 1, 1, 1, 0), 4)]:
            for bit, flip, m in product((False, True), (False, True), (0, 1, 2, 4)):
                new, out, bank = wire_step(word, k, bit, m, 3, 1, flip)
                self.assertEqual(wire_step(new, k, out, bank, 3, 1, flip, reverse=True),
                                 (word, bit, m))

    def test_moving_wire(self):
        for first in range(28):
            word, hidden = (0,) + (1,) * 55, 0
            bit = history(word, 28)
            for index in range(29):
                word, bit, hidden = wire_step(word, 28, bit, hidden, 28, 1, index == first)
                self.assertEqual(bit ^ history(word, 28), index == 28 and first == 0)

    def test_invalid_states(self):
        for args in [(0, 1, True, 0), (2, 1, 1, 0), (2, 1, True, 3),
                     (2, 3, False, 4), (2, 3, False, -1)]:
            with self.assertRaises(ValueError):
                step(*args)
