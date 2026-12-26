import unittest
from itertools import product

from atlas.goal_hold import build, decode_age, phase_goal


class GoalHoldTests(unittest.TestCase):
    def check(self, f, h):
        g = build(f, h)
        n, rank = len(f), len(set(f))
        self.assertEqual(g.size, n + h * (n - rank))
        self.assertEqual(set(g.permutation), set(range(g.size)))
        self.assertEqual(len(decode_age(g)), (n-rank)*(h+1))
        if rank < n:
            self.assertTrue(any(g.run(x, h+1)[-1] not in set(f) for x in range(n)))
        for x in range(n):
            expected = x
            self.assertEqual(g.trace(x)[0], x)
            for label in g.trace(x)[1:]:
                expected = f[expected]
                self.assertEqual(label, expected)

    def test_exhaustive_maps(self):
        for n in range(1, 6):
            for f in product(range(n), repeat=n):
                for h in range(4):
                    self.check(f, h)

    def test_permutations_need_no_private_chain(self):
        for f in ((0, 1, 2), (1, 2, 0), (1, 0, 3, 2)):
            g = build(f, 9)
            self.assertEqual(g.size, len(f))
            self.assertEqual(g.permutation, f)

    def test_rank_one_and_decrement(self):
        for f in ((0, 0, 0, 0), (0, 0, 1, 2, 3, 4)):
            self.check(f, 2)

    def test_zero_horizon(self):
        g = build((0, 0, 1), 0)
        self.assertEqual(g.size, 3)
        self.assertEqual(g.trace(0), (0,))
        self.assertEqual(g.trace(1), (1,))
        self.assertEqual(g.trace(2), (2,))

    def test_phase_goal(self):
        for h in (1, 5, 100):
            g = phase_goal(h)
            decoder = decode_age(g)
            self.assertEqual(g.size, 6+4*h)
            for goal in (4, 5):
                self.assertEqual(g.labels.count(goal), 1+2*h)
            for x in range(4):
                state = x
                for age in range(1, h+1):
                    state = g.permutation[state]
                    self.assertEqual(decoder[state], (x, age))
                    target = g.labels[state]-4
                    self.assertEqual(target, (x//2) ^ (x%2))
                    for polarity in (0, 1):
                        action = target ^ polarity
                        self.assertEqual(action ^ polarity, target)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            build((), 1)
        with self.assertRaises(ValueError):
            build((0, 2), 1)
        with self.assertRaises(ValueError):
            build((0, 1), -1)


if __name__ == "__main__":
    unittest.main()
