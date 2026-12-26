"""Finite reflections and the limits of a local record, using the raw exchange rule."""
from itertools import product
import unittest

from atlas.test_exchange_pulse import step
from atlas.test_pulse_wake import rewind_one, two_layer_read


def path(depth):
    return tuple((i, i + 1) for i in range(depth + 1))


def orbit(edges, bits, ticks, advance=step):
    """Store both layers at each time, including the preparation."""
    older = (bits[0],) + tuple(1 - x for x in bits[1:])
    pairs = [(older, bits)]
    for _ in range(ticks):
        pairs.append(advance(edges, *pairs[-1]))
    return pairs


def probe(pair, r):
    return tuple(layer[r] for layer in pair)


class PulseEchoTests(unittest.TestCase):
    def test_first_difference_in_both_directions(self):
        # Compare raw trajectories on two lengths. The longer path is tested
        # before its boundary can influence any of the probed sites.
        for depth in range(2, 10):
            for advance in (step, rewind_one):
                ticks = 4 * depth + 3
                small, large = (
                    orbit(path(d), (0,) * (d + 1), ticks, advance)
                    for d in (depth, 2 * depth)
                )
                for r in range(depth + 1):
                    first = next(n for n in range(ticks + 1)
                                 if probe(small[n], r) != probe(large[n], r))
                    expected = ticks - 2 * r if r < depth else 2 * depth + 4
                    self.assertEqual(first, expected)

    def test_sharp_deadline_for_light(self):
        for cap in range(2, 14):
            failures = []
            for depth in range(2, cap + 1):
                states = orbit(path(depth), (0,) * (depth + 1), 4 * cap + 1)
                first = next(n for n, p in enumerate(states)
                             if two_layer_read(*p) != (n >= 6))
                self.assertEqual(first, 4 * depth + 1)
                failures.append(first)
            self.assertEqual(max(failures), 4 * cap + 1)

    def check_network(self, edges, levels):
        depth = max(levels)
        far = {r for r, d in enumerate(levels) if d == depth}
        span = 2 * depth + 3
        for bits in product((0, 1), repeat=len(edges)):
            states = orbit(edges, bits, 4 * span)
            current = bits
            for leg in range(1, 5):
                depart, arrive = ({0}, far) if leg % 2 else (far, {0})
                current = tuple(x ^ (r in depart) for r, x in enumerate(current))
                older = tuple(x if r in arrive else 1 - x for r, x in enumerate(current))
                self.assertEqual(states[leg * span], (older, current))
            for n, pair in enumerate(states):
                present = any(None in layer for layer in pair)
                self.assertEqual(present, n % span != 0)
            self.assertEqual(states[-1], states[0])
            self.assertNotIn(states[0], states[1:-1])
            lit = [n for n, p in enumerate(states[:-1]) if two_layer_read(*p)]
            offset = 0 if bits[0] == bits[1] else 2 * span
            self.assertEqual(lit, list(range(offset + 6, offset + 4 * depth + 1)))
            self.assertEqual(len(lit), max(0, 4 * depth - 5))

    def test_complete_period_all_path_phases(self):
        for depth in range(1, 7):
            self.check_network(path(depth), range(depth + 1))

    def test_split_merge_and_wide_exit(self):
        # A split, same-level adjacencies, a merger and a two-edge exit.
        diamond = ((0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (4, 6))
        self.check_network(diamond, (0, 1, 1, 2, 2, 3, 3))

    def test_one_site_has_shorter_period(self):
        for bit in (0, 1):
            states = orbit(path(0), (bit,), 6)
            self.assertEqual(states[0], states[-1])
            self.assertNotIn(states[0], states[1:-1])

    def test_short_branch_prevents_reflection(self):
        # At depth 1 the second slot has no neighbour at depth 2.
        tree = ((0, 1), (1, 2), (1, 3), (3, 4))
        states = orbit(tree, (0, 0, 0, 0), 7)
        self.assertIsNone(states[6][1][1])
        self.assertNotEqual(states[7], ((0, 1, 1, 0), (1, 0, 0, 0)))
