"""Raw finite checks for a reversible, delayed two-loop pulse relay."""
from itertools import product
import unittest

from atlas.test_pulse_echo import orbit, path
from atlas.test_pulse_ends import label


def compare_ends(u, v):
    if u is None or v is None:
        return 0
    if u[0] != u[1] or u[0] is None or v[0] == v[1] or None in v:
        return 0
    return 1 if u[1] == v[1] else -1


def toggle(previous, probe):
    if previous is None:
        return probe
    return None if previous == probe else previous


def relay_step(rows, probes):
    return [[toggle(row[-1], probe)] + row[:-1]
            for row, probe in zip(rows, probes)]


def run_relay(depth, bits, marks=()):
    period = 4 * (2 * depth + 3)
    radius = (depth + 1) // 2
    states = orbit(path(depth), bits, period * 3)
    rows = [[None] * period, [None] * period]
    for t in marks:
        rows[0][period-1-t] = tuple(None if layer[0] is None else 1-layer[0]
                                    for layer in states[t])
    samples = []
    for n, state in enumerate(states[:-1]):
        probes = ((state[0][0], state[1][0]), (state[0][-1], state[1][-1]))
        rows = relay_step(rows, probes)
        samples.append(compare_ends(rows[0][radius - 1], rows[1][radius - 1]))
        if n + 1 == 2 * period:
            after_two = rows
    return period, radius, samples, after_two, states


class PulseRelayTests(unittest.TestCase):
    def test_delayed_samples_repeat_and_drain(self):
        for depth in range(1, 6):
            for bits in product((0, 1), repeat=depth + 1):
                period, radius, samples, rows, states = run_relay(depth, bits)
                sign = 1 if bits[0] == bits[-1] else -1
                direct = [label(state) for state in states[:period]]
                expected = [0] * (radius - 1) + direct + [0] * period + direct
                self.assertEqual(samples, expected[:len(samples)])
                self.assertEqual(samples[radius-1], sign)
                self.assertEqual(rows, [[None] * period, [None] * period])
                self.assertEqual(sum(samples[:2*period]), sign * (2 if depth == 1 else 6))

    def test_identical_clock_different_program(self):
        for depth in range(1, 6):
            for bits in product((0, 1), repeat=depth+1):
                period, _, direct, _, clock = run_relay(depth, bits)
                _, _, once, single, fixed = run_relay(depth, bits, [0])
                _, _, reverse, _, inverted = run_relay(depth, bits, range(period))
                self.assertEqual(clock, fixed)
                self.assertEqual(clock, inverted)
                self.assertEqual(single[0][-1], (1-bits[0], 1-bits[0]))
                self.assertEqual(single[0][:-1], [None] * (period-1))
                self.assertEqual(single[1], [None] * period)
                sign = 1 if bits[0] == bits[-1] else -1
                self.assertEqual(sum(once[:2*period]), sign * (0 if depth == 1 else 4))
                self.assertEqual(reverse, [-v for v in direct])

    def test_folded_layout(self):
        for depth in range(1, 101):
            radius = (depth+1)//2
            crossing = 2*depth+3
            for side in (0, 1):
                positions = []
                for hop in range(4*crossing+1):
                    phase = hop % crossing
                    distance = min(depth, max(phase-side*(depth % 2), 0), crossing-phase)
                    positions.append(depth-distance if side else distance)
                self.assertEqual(positions[0], side*depth)
                self.assertEqual(positions[-1], side*depth)
                self.assertEqual(positions[radius], radius)
                self.assertTrue(all(abs(a-b) <= 1 for a, b in zip(positions, positions[1:])))

    def test_reset_requires_just_the_observed_blocks(self):
        for width in range(1, 5):
            for word in product(((0, 0), (0, 1), (None, 0)), repeat=2*width):
                rows = [[None] * width, [None] * width]
                for probe in word:
                    rows = relay_step(rows, (probe, (1, 1)))
                self.assertEqual(rows == [[None] * width, [None] * width],
                                 word[:width] == word[width:])

    def test_inverse_on_arbitrary_dirty_rows(self):
        for width in range(1, 5):
            for rows in product((None, (0, 0), (1, 0)), repeat=2 * width):
                original = [list(rows[:width]), list(rows[width:])]
                probes = ((0, 1), (1, 0))
                shifted = relay_step(original, probes)
                restored = [row[1:] + [toggle(row[0], probe)]
                            for row, probe in zip(shifted, probes)]
                self.assertEqual(restored, original)

    def test_named_edge_cases(self):
        self.assertEqual(compare_ends((0, 0), (0, 1)), -1)
        self.assertEqual(compare_ends((0, 1), (0, 1)), 0)
        self.assertEqual(compare_ends((1, 0), (0, 1)), 0)
        self.assertEqual(compare_ends(None, (0, 1)), 0)
        self.assertEqual(compare_ends((0, 0), (1, None)), 0)
        self.assertEqual(toggle(None, (0, 1)), (0, 1))
        self.assertIsNone(toggle((0, 1), (0, 1)))


if __name__ == "__main__":
    unittest.main()
