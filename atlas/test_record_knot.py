import itertools
import random
import unittest

from atlas.record_knot import (
    backward_layers, ball, children, evolve, forward_layers, inverse,
    neighbours, neighbour_parity, step, xor_balls,
)


ROOT = ()


class RecordKnotTests(unittest.TestCase):
    def test_tree_addresses_and_ball_sizes(self):
        self.assertEqual(children(ROOT), ((0,), (1,), (2,), (3,)))
        self.assertEqual(neighbours((2, 1)), ((2,), (2, 1, 0), (2, 1, 1), (2, 1, 2)))
        for radius in range(7):
            self.assertEqual(len(ball(radius=radius)), 2 * 3**radius - 1)

    def test_exact_layers_and_backwards_swap(self):
        for n in range(1, 8):
            self.assertEqual(evolve(({ROOT}, {ROOT}), n), forward_layers(n))
            self.assertEqual(evolve(({ROOT}, {ROOT}), -n), backward_layers(n))
            a, b = forward_layers(n)
            self.assertEqual(a, ball(radius=n - 1))
            self.assertEqual(b, ball(radius=n))
            self.assertEqual(backward_layers(n), (b, a))

    def test_root_tick_and_inverse(self):
        initial = ({ROOT}, {ROOT})
        self.assertEqual(step(initial), ({ROOT}, {ROOT, *children(ROOT)}))
        self.assertEqual(inverse(step(initial)), initial)
        self.assertEqual(step(inverse(initial)), initial)

    def test_linearity_superposition_and_arbitrary_seeds(self):
        seeds = [
            ({ROOT, (0,)}, {(1,), (2, 0)}),
            ({(3, 1), (0, 2, 2)}, {ROOT, (1, 0)}),
        ]
        for left in seeds:
            for right in seeds:
                joined = (left[0] ^ right[0], left[1] ^ right[1])
                got = step(joined)
                expected = (step(left)[0] ^ step(right)[0], step(left)[1] ^ step(right)[1])
                self.assertEqual(got, expected)

    def test_negative_and_positive_evolution_roundtrip(self):
        state = ({ROOT, (0,), (2, 1)}, {ROOT, (3, 2, 0)})
        for ticks in range(-7, 8):
            self.assertEqual(evolve(evolve(state, ticks), -ticks), state)

    def test_randomised_roundtrips(self):
        rng = random.Random(0xC0DE)
        for _ in range(150):
            nodes = [tuple(rng.randrange(4 if not i else 3) for i in range(rng.randrange(5)))
                     for _ in range(rng.randrange(16))]
            state = (set(nodes[::2]), set(nodes[1::2]))
            ticks = rng.randrange(-8, 9)
            self.assertEqual(evolve(evolve(state, ticks), -ticks), state)

    def test_masking_by_independent_bits_exhaustive_small_cone(self):
        # One observed site after one step sees the XOR of the five
        # initial sites in its own ball. The seed at the root is fixed.
        for v in (ROOT, (0,)):
            others = sorted(ball(v, 1) - {ROOT})
            for seed in (False, True):
                values = []
                for bits in itertools.product((0, 1), repeat=len(others)):
                    active = {node for node, bit in zip(others, bits) if bit}
                    if seed:
                        active.add(ROOT)
                    out = step((active, active))[1]
                    self.assertEqual(v in out, bool((seed + sum(bits)) % 2))
                    values.append(v in out)
                self.assertEqual(sum(values), 8)

    def test_xor_of_separated_balls(self):
        for centers in [{(0,), (3,)}, {ROOT, (0,), (1, 2)}, {(3, 2, 1), (0, 1)}]:
            for n in range(1, 6):
                expected = xor_balls(centers, n - 1), xor_balls(centers, n)
                self.assertEqual(evolve((centers, centers), n), expected)
                self.assertEqual(evolve((centers, centers), -n), expected[::-1])

    def test_two_central_marks_are_not_permanent_evidence(self):
        seeds = {ROOT, (0,)}
        for n in range(2, 7):
            past, now = evolve((seeds, seeds), n)
            self.assertNotIn(ROOT, past | now)
            self.assertEqual(len(now), 2 * 3**n)

    def test_seed_flip_against_occupied_background(self):
        background = ({(0,), (3, 2)}, {ROOT, (0, 2, 1)})
        marked = tuple(layer ^ {ROOT} for layer in background)
        for n in range(1, 6):
            a = evolve(background, n)
            b = evolve(marked, n)
            self.assertEqual((a[0] ^ b[0], a[1] ^ b[1]), forward_layers(n))

    def test_neighbour_parity_is_xor_of_neighbour_sets(self):
        left = {ROOT, (0,)}
        right = {(0,), (1, 0)}
        self.assertEqual(neighbour_parity(left ^ right),
                         neighbour_parity(left) ^ neighbour_parity(right))


if __name__ == "__main__":
    unittest.main()
