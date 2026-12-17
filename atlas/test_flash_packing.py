# atlas/test_flash_packing.py
from itertools import permutations
import unittest
from flash_packing import (
    advance, audit_permutation, is_permutation, is_quiet,
    non_injective_counterexample, sharp_cyclic_example,
)

class TestFlashPacking(unittest.TestCase):
    def test_exhaustive_up_to_n5(self) -> None:
        checked = 0
        for n in range(6):
            for perm in permutations(range(n)):
                for mask in range(1 << n):
                    flashes = frozenset(i for i in range(n) if mask & (1 << i))
                    for k in range(4):
                        if not is_quiet(perm, flashes, k):
                            self.assertRaises(ValueError, audit_permutation, perm, flashes, k)
                            continue
                        checked += 1
                        a = audit_permutation(perm, flashes, k)
                        delayed = sum(advance(perm, s, k + 1) not in flashes for s in flashes)
                        self.assertEqual((a.delayed_returns, a.lower_bound), (delayed, (k + 1) * len(flashes) + delayed))
                        self.assertTrue(a.excess_gap >= 0 and a.flash_free_states >= 0 and a.total_states >= a.lower_bound)
                        self.assertEqual((a.slack, a.total_states), (a.excess_gap + a.flash_free_states, a.lower_bound + a.excess_gap + a.flash_free_states))
        self.assertGreater(checked, 0)

    def test_sharp_cyclic_family(self) -> None:
        for k in range(5):
            for f in range(1, 6):
                for m in range(f + 1):
                    perm, flashes = sharp_cyclic_example(f, m, k)
                    a = audit_permutation(perm, flashes, k)
                    self.assertTrue(is_permutation(perm) and is_quiet(perm, flashes, k))
                    self.assertEqual((a.total_states, a.flashes, a.delayed_returns), ((k + 1) * f + m, f, m))
                    self.assertEqual((a.excess_gap, a.flash_free_states, a.slack, a.flash_free_cycles), (0, 0, 0, ()))
                    self.assertEqual({advance(perm, 0, t) for t in range(len(perm))}, set(range(len(perm))))

    def test_slack_and_non_injective_counterexample(self) -> None:
        a = audit_permutation((1, 2, 3, 0, 5, 4), {0}, k=1)
        self.assertEqual((a.lower_bound, a.first_return_gaps, a.excess_gap, a.flash_free_states, a.slack, a.flash_free_cycles), (3, {0: 4}, 1, 2, 3, ((4, 5),)))
        for k in range(1, 7):
            step, flashes = non_injective_counterexample(k)
            self.assertTrue(not is_permutation(step) and len(flashes) == 2 and is_quiet(step, flashes, k))
            self.assertEqual({advance(step, s, k + 1) in flashes for s in flashes}, {True, False})
            self.assertLess(len(step), 2 * k + 3)
            self.assertRaises(ValueError, audit_permutation, step, flashes, k)

if __name__ == "__main__":
    unittest.main()
