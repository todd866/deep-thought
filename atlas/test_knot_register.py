"""Finite checks for the root register carried by the reversible tree pulse."""

from itertools import product, permutations
import unittest

from atlas.record_knot import inverse, step


ROOT = ()


def root_trace(seed, length):
    """Return B_0, ..., B_length for matched initial fields (x, x)."""
    state = (set(seed), set(seed))
    out = []
    for _ in range(length + 1):
        out.append(int(ROOT in state[1]))
        if len(out) <= length:
            state = step(state)
    return out


def table_value(table, left, right):
    """Read a 4-bit truth table, indexed by (left, right)."""
    return (table >> (left | (right << 1))) & 1


class KnotRegisterTests(unittest.TestCase):
    def test_all_binary_gates_and_readouts_leave_one_register(self):
        # Include both root values and short, genuinely reachable prefixes.
        samples = []
        for depth in range(4):
            vertex = (0,) * depth
            for seed in ({vertex}, {ROOT, vertex}, set()):
                samples.append((seed, root_trace(seed, 8)))

        # Start m at false at t=0, but only judge after the small warmup.
        for warmup in (2, 3, 4):
            survivors = []
            for gate, readout in product(range(16), repeat=2):
                correct = True
                for _, bits in samples:
                    memory = 0
                    for t in range(len(bits) - 1):
                        memory ^= table_value(gate, bits[t], bits[t + 1])
                        if t + 1 >= warmup:
                            observed = table_value(readout, memory, bits[t + 1])
                            if observed != bits[0]:
                                correct = False
                                break
                    if not correct:
                        break
                if correct:
                    survivors.append((gate, readout))
            self.assertEqual(survivors, [(6, 6)])

    def test_root_pulse_is_exactly_a_finite_run_of_ones(self):
        for depth in range(1, 6):
            vertex = (0,) * depth
            self.assertEqual(root_trace({ROOT, vertex}, depth + 3), [1] * depth + [0] * 4)

    def test_three_state_old_reading_permutations_repeat_after_six(self):
        # Both matched fields are evolved for the same number of steps.
        # Every permutation on three states has sixth power identity.
        zero_trace = root_trace(set(), 8)
        pulse = root_trace({ROOT, (0,) * 6}, 8)
        self.assertNotEqual(zero_trace[0], pulse[0])
        self.assertEqual(pulse[6:], zero_trace[6:])
        perms = tuple(permutations(range(3)))
        for actions in product(perms, repeat=2):
            for initial in range(3):
                left = right = initial
                for tick, (a, b) in enumerate(zip(zero_trace, pulse)):
                    left = actions[a][left]
                    right = actions[b][right]
                    if tick >= 5:
                        self.assertEqual(left, right)

    def test_all_prefixes_and_one_shot_register(self):
        # Each transition contributes a single site on a fixed ray.
        # A second initially blank tree with a mark at the root controls
        # the write via the current B signal one edge away.
        for word in product((0, 1), repeat=5):
            seed = {(0,) * i for i, bit in enumerate(word)
                    if bit != (word[i-1] if i else 0)}
            self.assertEqual(root_trace(seed, len(word)-1), list(word))
            source = (seed, seed)
            control = ({ROOT}, {ROOT})
            memory = 0
            for _ in range(len(word)):
                before = (source, control, memory)
                memory ^= int(ROOT in source[1] and (0,) not in control[1])
                source, control = step(source), step(control)
                self.assertEqual(memory, word[0])
                a, b = inverse(source), inverse(control)
                blank = memory ^ int(ROOT in a[1] and (0,) not in b[1])
                self.assertEqual((a, b, blank), before)


if __name__ == "__main__":
    unittest.main()
