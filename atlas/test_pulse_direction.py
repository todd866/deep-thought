"""Independent finite checks for the signed direction command."""
from itertools import product
import unittest

from atlas.test_exchange_pulse import step
from atlas.test_pulse_echo import orbit, path
from atlas.test_pulse_wake import two_layer_read


def swap_layers(pair):
    return pair[1], pair[0]


def j(pair):
    if not two_layer_read(*pair):
        return 0
    return 1 if pair[1][1] else -1


def command(previous, current):
    return j(previous) + j(current)


def commands(edges, bits, ticks):
    states = orbit(edges, bits, ticks)
    return states, [command(a, b) for a, b in zip(states, states[1:])]


class PulseDirectionTests(unittest.TestCase):
    def test_adjacent_commands_are_bounded_and_reverse_odd(self):
        for depth in range(2, 6):
            edges = path(depth)
            for bits in product((0, 1), repeat=depth + 1):
                states, values = commands(edges, bits, 8 * depth + 12)
                self.assertTrue(all(value in (-1, 0, 1) for value in values))
                reversed_values = [
                    command(swap_layers(b), swap_layers(a))
                    for a, b in zip(states, states[1:])
                ]
                self.assertEqual(reversed_values, [-value for value in values])

    def test_path_phases_have_two_signed_boundary_commands(self):
        for depth in range(2, 7):
            for bits in product((0, 1), repeat=depth + 1):
                _, values = commands(path(depth), bits, 8 * depth + 12)
                sign = 2 - 4 * bits[1]
                active = [value for value in values if value]
                self.assertEqual(active, [sign // 2, sign // 2])
                self.assertEqual(sum(values), sign)

    def test_diamond_and_depth_one_controls(self):
        diamond = ((0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (4, 6))
        levels = (0, 1, 1, 2, 2, 3, 3)
        for bits in product((0, 1), repeat=len(diamond)):
            _, values = commands(diamond, bits, 8 * max(levels) + 12)
            sign = 2 - 4 * bits[1]
            active = [value for value in values if value]
            self.assertEqual(active, [sign // 2, sign // 2])
            self.assertEqual(sum(values), sign)

        for bits in product((0, 1), repeat=2):
            _, values = commands(path(1), bits, 8 + 12)
            self.assertEqual(sum(values), 0)
            self.assertEqual([value for value in values if value], [])

    def test_complementing_origin_phases_negates_commands(self):
        for depth in range(2, 6):
            for bits in product((0, 1), repeat=depth + 1):
                complement = (1 - bits[0], 1 - bits[1]) + bits[2:]
                states, values = commands(path(depth), bits, 8 * depth + 12)
                other, opposite = commands(path(depth), complement, 8 * depth + 12)
                self.assertEqual(
                    [two_layer_read(*pair) for pair in states],
                    [two_layer_read(*pair) for pair in other],
                )
                self.assertEqual(opposite, [-value for value in values])

    def test_exact_ambiguity_even_with_all_comparisons(self):
        # The equality relation on a binary sequence is encoded losslessly by
        # recording agreement with its first bit, plus all blank positions.
        for depth in range(2, 6):
            groups = {}
            for bits in product((0, 1), repeat=depth + 1):
                states, values = commands(path(depth), bits, 8 * depth + 12)
                comparisons = tuple(
                    None if x is None else x == bits[0]
                    for _, current in states[:-1] for x in current
                )
                groups.setdefault(comparisons, []).append((bits, sum(values)))
            self.assertEqual(len(groups), 2 ** depth)
            for choices in groups.values():
                self.assertEqual(len(choices), 2)
                (b, forward), (c, backward) = choices
                self.assertEqual(c, tuple(1 - x for x in b))
                self.assertEqual(forward, -backward)
                self.assertEqual(abs(forward), 2)

    def test_playback_is_half_period_shift(self):
        for depth in range(2, 6):
            period = 8 * depth + 12
            half = period // 2
            for bits in product((0, 1), repeat=depth + 1):
                states = orbit(path(depth), bits, period)
                lights = [two_layer_read(*p) for p in states[:-1]]
                self.assertEqual([lights[-t] for t in range(period)],
                                 lights[half:] + lights[:half])

    def test_joint_program_reverses_with_the_source(self):
        edges = path(3)
        # A five-cycle distinguishes the signs and both completed steps.
        program = (2, 4, 1, 0, 3)

        def run(pair, register, count):
            for _ in range(count):
                following = step(edges, *pair)
                value = command(pair, following)
                if value == 1:
                    register = program[register]
                elif value == -1:
                    register = program.index(register)
                pair = following
            return pair, register

        for phase in (0, 1):
            states = orbit(edges, (phase, phase, 1, 0), 36)
            for ticks in (6, 10, 13, 19, 36):
                forward, register = run(states[0], 0, ticks)
                self.assertEqual(forward, states[ticks])
                self.assertNotEqual(register, 0)
                recovered = run(swap_layers(forward), register, ticks)
                self.assertEqual(recovered, (swap_layers(states[0]), 0))


if __name__ == "__main__":
    unittest.main()
