"""Signed two-boundary pulse checks on paths and a paired diamond."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path


def label(state, left=0, right=-1):
    old, current = state
    ends = (old[left], current[left], old[right], current[right])
    if None in ends or old[left] != current[left] or old[right] == current[right]:
        return 0
    return 1 if current[left] == current[right] else -1


def kick(states, n):
    return label(states[n]) + label(states[(n + 1) % len(states)])


def complement_except(pair, keep):
    return tuple(tuple(x if x is None or i in keep else 1 - x
                       for i, x in enumerate(layer)) for layer in pair)


class PulseEndsTests(unittest.TestCase):
    def check_orbit(self, edges, bits, depth, far_count=1):
        T = 2 * depth + 3
        period = 4 * T
        whole = orbit(edges, bits, period)
        self.assertEqual(whole[0], whole[-1])
        states = whole[:-1]
        far = set(range(len(edges) - far_count, len(edges)))
        commands = [kick(states, n) for n in range(period)]
        active = [x for x in commands if x]
        expected = 4 if depth == 1 else 12
        self.assertEqual(len(active), expected)
        self.assertEqual(set(active), {1 if bits[0] == bits[-1] else -1})
        self.assertEqual(sum(active), expected * (1 if bits[0] == bits[-1] else -1))

        for n in range(period):
            inverse = tuple(reversed(states[(-n) % period]))
            self.assertEqual(inverse, complement_except(states[n], {0}))
            self.assertEqual(inverse, complement_except(states[(n + 2 * T) % period], far))

        # Relabelling every bit preserves the gate and its signed schedule.
        flipped = tuple(1 - x for x in bits)
        other = orbit(edges, flipped, period)[:-1]
        self.assertEqual([label(x) for x in states], [label(x) for x in other])
        self.assertEqual(commands, [kick(other, n) for n in range(period)])

    def test_paths_all_initial_phases(self):
        for depth in range(1, 7):
            edges = path(depth)
            for bits in product((0, 1), repeat=depth + 1):
                self.check_orbit(edges, bits, depth)

    def test_diamond_with_paired_latter_edges(self):
        edges = ((0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (4, 6))
        for bits in product((0, 1), repeat=len(edges)):
            self.check_orbit(edges, bits, 3, far_count=2)

    def test_rewind_from_inside_a_cycle(self):
        # Reverse only the source and keep stepping forward by the raw rule.
        from atlas.test_exchange_pulse import step
        edges = path(4)
        for bits in ((1, 1, 0, 1, 1), (0, 1, 0, 1, 1)):
            states = orbit(edges, bits, 53)
            for n in range(1, len(states)):
                register = sum(kick(states, i) for i in range(n)) % 5
                p = states[n][::-1]
                for _ in range(n):
                    q = step(edges, *p)
                    register = (register + label(p) + label(q)) % 5
                    p = q
                self.assertEqual((p, register), (states[0][::-1], 0))

    def test_boundary_conditions_are_required(self):
        state = ((0, 0, 1), (0, 1, 0))
        self.assertEqual(label(state), 1)
        self.assertEqual(label(((0, 1, 1), state[1])), 1)
        for changed in (((None, 0, 1), state[1]),
                        ((1, 0, 1), state[1]),
                        ((0, 0, 1), (0, 1, 1))):
            self.assertEqual(label(changed), 0)


if __name__ == "__main__":
    unittest.main()
