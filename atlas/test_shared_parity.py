"""Exact checks for synchronized streams sharing one length-parity bit."""
from itertools import product
import unittest


def decode_margin(z, parity, n):
    return z if (z & 1) == parity else z - (n + 2)


def decode_yes(z, parity):
    return (z & 1) == parity


def propagate(n, d):
    """Iteratively propagate (margins, residues, parity) across lengths 0..n."""
    mod = n + 2
    steps = tuple(product((-1, 1), repeat=d))
    frontier = {((0,) * d, (0,) * d, 0)}
    reached = set(frontier)
    for _ in range(n):
        frontier = {
            (
                tuple(m + v for m, v in zip(ms, vs)),
                tuple((z + v) % mod for z, v in zip(zs, vs)),
                p ^ 1,
            )
            for ms, zs, p in frontier
            for vs in steps
        }
        reached |= frontier
    return reached


class SharedParityTest(unittest.TestCase):
    def test_reachable_states_all_interruptions(self):
        for n in (3, 5, 7):
            for d in (1, 2, 3):
                with self.subTest(n=n, d=d):
                    reached = propagate(n, d)
                    states = {(zs, p) for _, zs, p in reached}
                    self.assertEqual(len(states), (n + 1) ** d + n ** d)
                    self.assertEqual(len(reached), len(states))
                    self.assertEqual(sum(p == 0 for _, p in states), n ** d)
                    self.assertEqual(sum(p == 1 for _, p in states), (n + 1) ** d)
                    for ms, zs, p in reached:
                        for m, z in zip(ms, zs):
                            self.assertEqual(decode_margin(z, p, n), m)
                            if m != 0:
                                self.assertEqual(decode_yes(z, p), m > 0)

    def test_total_state_budget_threshold(self):
        for n in (5, 7, 9, 11, 99):
            for d in range(1, 7):
                with self.subTest(n=n, d=d):
                    self.assertEqual(2 * (n + 2) ** d < (2 * n + 1) ** d, d >= 2)
        self.assertFalse(2 * 5 ** 2 < 7 ** 2)
        self.assertTrue(2 * 5 ** 3 < 7 ** 3)
        for d in range(1, 7):
            self.assertEqual(2 * 5 ** d < 7 ** d, d >= 3)

    def test_single_missed_shared_pulse_inverts_every_strict_answer(self):
        reached = propagate(9, 3)
        for ms, zs, p in reached:
            for m, z in zip(ms, zs):
                if m != 0:
                    self.assertEqual(decode_yes(z, p), m > 0)
                    self.assertEqual(decode_yes(z, p ^ 1), m < 0)
        word = ((1, 1, 1),) * 2 + ((1, -1, 1),) * 3 + ((-1, -1, 1),) * 2 + ((-1, -1, -1),)
        zs, p_ok, p_miss = (0, 0, 0), 0, 0
        for idx, vs in enumerate(word):
            zs = tuple((z + v) % 11 for z, v in zip(zs, vs))
            p_ok ^= 1
            p_miss ^= idx != 3
        self.assertEqual((zs, p_ok, p_miss), ((2, 7, 6), 0, 1))
        self.assertEqual(tuple(decode_yes(z, p_ok) for z in zs), (True, False, True))
        self.assertEqual(tuple(decode_yes(z, p_miss) for z in zs), (False, True, False))
        self.assertIn(((-9, 7, -5), zs, p_miss), reached)


if __name__ == "__main__":
    unittest.main()
