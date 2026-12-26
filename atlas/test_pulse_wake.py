"""Finite checks for the distance-indexed wake in an exchange pulse."""
from itertools import product
import unittest

from atlas.test_exchange_pulse import step


def line_graph(edges):
    """Return the adjacency relation of slots (the line graph of ``edges``)."""
    return tuple(
        frozenset(j for j, other in enumerate(edges) if j != i and set(edge) & set(other))
        for i, edge in enumerate(edges)
    )


def distances(edges, seeds):
    adjacency = line_graph(edges)
    out = [None] * len(edges)
    frontier = list(seeds)
    for slot in frontier:
        out[slot] = 0
    while frontier:
        slot = frontier.pop(0)
        for neighbour in adjacency[slot]:
            if out[neighbour] is None:
                out[neighbour] = out[slot] + 1
                frontier.append(neighbour)
    return tuple(out), adjacency


def wake_trace(edges, seeds, bits, length):
    """Run the raw exchange step, retaining the current layer at t=0..length."""
    old = tuple(bits[i] if i in seeds else 1 - bits[i] for i in range(len(edges)))
    current = tuple(bits)
    trace = [current]
    for _ in range(length):
        _, following = step(edges, old, current)
        old, current = current, following
        trace.append(current)
    return trace


def two_layer_read(previous, current):
    """Both slots must alternate, with opposite current phases."""
    pairs = ((previous[0], current[0]), (previous[1], current[1]))
    distinct_d = all(a is not None and b is not None and a != b for a, b in pairs)
    return distinct_d and current[0] != current[1]


def rewind_one(edges, previous, current):
    """Use reversibility to recover the layer before ``previous``."""
    _, before_previous = step(edges, current, previous)
    return before_previous, previous


class PulseWakeTests(unittest.TestCase):
    def assert_wake(self, edges, seeds, horizon):
        distances_, adjacency = distances(edges, seeds)
        self.assertNotIn(None, distances_)
        for bits in product((0, 1), repeat=len(edges)):
            trace = wake_trace(edges, seeds, bits, horizon)
            self.assertEqual(len(trace), horizon + 1)
            for slot, distance in enumerate(distances_):
                first_blank = 2 * distance + 1
                self.assertTrue(all(state[slot] is not None for state in trace[:first_blank]))
                self.assertIsNone(trace[first_blank][slot])

                # A slot whose line-graph frontier continues outward has no
                # terminal boundary in this local window.  This is deliberately
                # a finite check, rather than an assertion about infinite time.
                if any(distances_[neighbour] == distance + 1 for neighbour in adjacency[slot]):
                    onset = 2 * distance + 4
                    expected = bits[slot] ^ (onset % 2) ^ int(distance > 0)
                    self.assertEqual(trace[onset][slot], expected)
                    self.assertIsNotNone(trace[onset][slot])

    def test_path_and_branching_tree_lengths_and_wakes(self):
        self.assert_wake(((0, 1), (1, 2), (2, 3)), {0}, 8)
        self.assert_wake(((0, 1), (1, 2), (1, 3), (3, 4)), {0}, 8)

    def test_additional_graph_and_multiple_seeds(self):
        self.assert_wake(((0, 1), (1, 2), (2, 0), (2, 3), (3, 4)), {0, 3}, 8)

    def test_terminal_boundary_is_a_finite_negative_control(self):
        edges = ((0, 1), (1, 2), (2, 3))
        trace = wake_trace(edges, {0}, (0, 0, 0), 9)
        # The d=2 leaf is blank again at the first boundary failure.
        self.assertIsNone(trace[8][2])
        self.assertNotEqual(trace[8][2], trace[7][2])

    def test_adjacent_read_onsets_at_six_and_differs_from_all_d(self):
        edges = ((0, 1), (1, 2), (2, 3))
        # Both phases are checked, as are both orientations of an unequal pair.
        for bits in product((0, 1), repeat=3):
            trace = wake_trace(edges, {0}, bits, 12)
            schedule = [two_layer_read(trace[t - 1], trace[t]) for t in range(1, 13)]
            expected = [False] * 5 + [bits[0] == bits[1]] * 3 + [False] * 4
            self.assertEqual(schedule, expected)
            if bits[0] == bits[1]:
                self.assertTrue(all(trace[t - 1][i] is not None and trace[t][i] is not None
                                    and trace[t - 1][i] != trace[t][i]
                                    for t in (6, 7, 8) for i in (0, 1)))

            # The control has the same current layer and differs by one older bit.
            baseline = wake_trace(edges, set(), bits, 12)
            self.assertEqual(
                [two_layer_read(baseline[t - 1], baseline[t]) for t in range(1, 13)],
                [bits[0] != bits[1]] * 12,
            )

    def test_switch_orientation_on_both_sides_of_origin(self):
        edges = tuple((i, i + 1) for i in range(5))
        # The first terminal echo is at 12. Run both halves up to 11.
        for bits in product((0, 1), repeat=len(edges)):
            older = (bits[0],) + tuple(1 - x for x in bits[1:])
            past = future = (older, bits)
            for n in range(12):
                self.assertEqual(two_layer_read(*future), n >= 6 and bits[0] == bits[1])
                self.assertEqual(two_layer_read(*past), n >= 6 and bits[0] != bits[1])
                past = rewind_one(edges, *past)
                future = step(edges, *future)

    def test_rewind_then_forward_before_terminal_mismatch(self):
        edges = ((0, 1), (1, 2), (2, 3))
        trace = wake_trace(edges, {0}, (1, 1, 0), 7)
        previous, current = trace[6], trace[7]
        for index in range(7, 1, -1):
            previous, current = rewind_one(edges, previous, current)
            self.assertEqual((previous, current), (trace[index - 2], trace[index - 1]))

        # Forward replay of the finite path recovers the same layers; stopping
        # at t=7 keeps this check before the terminal leaf's t=8 mismatch.
        replay = [trace[0]]
        old, current = trace[0], trace[1]
        replay.append(current)
        for _ in range(1, 7):
            _, following = step(edges, old, current)
            old, current = current, following
            replay.append(current)
        self.assertEqual(replay, trace[:8])


if __name__ == "__main__":
    unittest.main()
