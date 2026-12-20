"""Exhaustive binary question-mask checks for private features and a free channel."""
from itertools import permutations, product
import math
import unittest


def unit_col(m, i):
    return tuple(1 if row == i else 0 for row in range(m))


def binary_masks(m, r):
    return [
        tuple(flat[i * r : (i + 1) * r] for i in range(m))
        for flat in product((0, 1), repeat=m * r)
    ]


def columns(mask):
    return tuple(zip(*mask))


def has_private_cols(mask):
    m, cols = len(mask), columns(mask)
    return all(unit_col(m, i) in cols for i in range(m))


def is_feasible(mask):
    # Test output requirements directly, without assuming any column structure.
    zero = (0,) * len(mask)
    outputs = {matvec(mask, state) for state in product((0, 1), repeat=len(mask[0]))
               if any(state)}
    return zero in outputs and all(unit_col(len(mask), i) in outputs for i in range(len(mask)))


def matvec(mask, state):
    return tuple(sum(a * b for a, b in zip(row, state)) for row in mask)


class PrivateFeaturesTest(unittest.TestCase):
    def test_exhaustive_r_eq_m_plus_1(self):
        for m in (1, 2, 3):
            r = m + 1
            zero_col = (0,) * m
            canonical = tuple(unit_col(m, i) for i in range(m)) + (zero_col,)
            expected_perms = set(permutations(canonical))

            masks = binary_masks(m, r)
            self.assertEqual(len(masks), 1 << (m * r))

            feasible = [mask for mask in masks if is_feasible(mask)]
            self.assertEqual(len(feasible), math.factorial(r))
            self.assertEqual({columns(mask) for mask in feasible}, expected_perms)

            all_states = list(product((0, 1), repeat=r))
            all_patterns = list(product((0, 1), repeat=m))
            for mask in feasible:
                cols = columns(mask)
                private_ch = [cols.index(unit_col(m, i)) for i in range(m)]
                free_ch = cols.index(zero_col)
                self.assertEqual(sorted(private_ch + [free_ch]), list(range(r)))

                by_pattern = {y: [] for y in all_patterns}
                for state in all_states:
                    y = matvec(mask, state)
                    self.assertIn(y, by_pattern)
                    by_pattern[y].append(state)

                for y in all_patterns:
                    sols = by_pattern[y]
                    self.assertEqual(len(sols), 2)
                    for i, ch in enumerate(private_ch):
                        self.assertEqual({s[ch] for s in sols}, {y[i]})
                    self.assertEqual({s[free_ch] for s in sols}, {0, 1})
                    varying = [c for c in range(r) if len({s[c] for s in sols}) > 1]
                    self.assertEqual(varying, [free_ch])

    def test_r_eq_m_impossible(self):
        for m in (1, 2, 3):
            masks = binary_masks(m, m)
            self.assertEqual(len(masks), 1 << (m * m))
            private_only = [mask for mask in masks if has_private_cols(mask)]
            self.assertEqual(len(private_only), math.factorial(m))
            for mask in private_only:
                self.assertNotIn((0,) * m, columns(mask))
            self.assertEqual([mask for mask in masks if is_feasible(mask)], [])


if __name__ == "__main__":
    unittest.main()
