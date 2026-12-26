import unittest
from itertools import product
from math import comb

from atlas.goal_revise import build, capacities, expected_size, growth_degree


class GoalRevisionTests(unittest.TestCase):
    def check(self, family, h):
        g = build(family, h)
        self.assertEqual(g.size, expected_size(family, h))
        for u in range(len(family)):
            self.assertEqual(set(g.permutations[u]), set(range(g.size)))
        n = len(family[0])
        for start in range(n):
            self.assertEqual(g.labels[g.starts[start]], start)
            for word_len in range(h + 1):
                for word in product(range(len(family)), repeat=word_len):
                    visible = start
                    observed = g.run(start, word)
                    self.assertEqual(len(observed), word_len)
                    for u, got in zip(word, observed):
                        visible = family[u][visible]
                        self.assertEqual(got, visible)

    def test_exhaustive_two_maps(self):
        for n in range(1, 4):
            maps = list(product(range(n), repeat=n))
            for f, g in product(maps, repeat=2):
                for h in range(4):
                    self.check((f, g), h)

    def test_horizon_zero_and_validation(self):
        self.check(((0, 0, 1), (1, 1, 2)), 0)
        with self.assertRaises(ValueError):
            build((), 1)
        with self.assertRaises(ValueError):
            build(((0, 2),), 1)
        with self.assertRaises(ValueError):
            build(((0,), (0, 1)), 1)

    def test_fixed_map_linear_formula(self):
        for f in ((0, 1, 2), (0, 0, 1), (0, 0, 0, 0), (0, 1, 2, 3, 3)):
            rank = len(set(f))
            self.assertEqual(growth_degree((f,)), int(rank < len(f)))
            for h in range(6):
                self.assertEqual(expected_size((f,), h), len(f) + h * (len(f) - rank))

    def test_reset_toggle_fibonacci_profile(self):
        reset = (0, 0)
        toggle = (1, 0)
        rows = capacities((reset, toggle), 7)
        self.assertEqual([sum(row) for row in rows], [2, 3, 5, 8, 13, 21, 34, 55])
        self.assertIsNone(growth_degree((reset, toggle)))
        self.assertEqual(expected_size((reset, toggle), 100), 1500520536206896083277)

    def test_two_resets(self):
        # Reset the low bit to the selected value. Preserve the high bit.
        family = ((0, 0, 2, 2), (1, 1, 3, 3))
        self.check(family, 4)
        self.assertIsNone(growth_degree(family))
        for h in range(8):
            self.assertEqual(expected_size(family, h), 4 * 2**h)

    def test_internal_predecessors_must_share_a_command(self):
        # Both labels reach both targets, with no collision under either input.
        self.assertEqual(growth_degree(((0, 1), (1, 0))), 0)
        # A three-cycle makes both predecessors of 0 recurrent for the reset.
        self.assertIsNone(growth_degree(((1, 2, 0), (0, 0, 2))))

    def test_ladders_and_return(self):
        for k in range(1, 8):
            ladder = tuple(tuple(x + (x == i) for x in range(k + 1))
                           for i in range(k))
            self.assertEqual(growth_degree(ladder), k)
            for h in range(12):
                total = sum((k + 1 - j) * comb(h, j) for j in range(k + 1))
                self.assertEqual(expected_size(ladder, h), total)
            back = tuple(range(k)) + (0,)
            self.assertIsNone(growth_degree(ladder + (back,)))


if __name__ == "__main__":
    unittest.main()
