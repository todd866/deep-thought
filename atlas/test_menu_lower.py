"""Exact Fraction lower bound on binary-question menus for unclocked memory."""
from fractions import Fraction
from itertools import combinations, product
import unittest

from atlas.test_unclocked_memory import run

AGES = (11, 12, 13, 14, 15, 18)
TARGETS = tuple(Fraction(s) for s in ("0.663", "0.896", "0.919", "0.9314", "0.93961"))
EPS = Fraction(1, 100)


def find_witness(age, suffix, target):
    scale = run((0,) * age, Fraction(1))
    for bit in (0, 1):
        prefix = (bit,) * (age - 3)
        err = (target - run(prefix + suffix)) / scale
        if abs(err) <= EPS:
            return prefix, err
    raise AssertionError(f"no prefix within {EPS} for age={age} suffix={suffix} target={target}")


class MenuLowerTest(unittest.TestCase):
    def test_grouped_thresholds(self):
        for replies in range(2, 10):
            width = replies - 1
            requests = (5 + width - 1) // width
            self.assertLess((requests-1)*width, 5)
            for threshold in range(1, 6):
                request = (threshold-1) // width
                self.assertLess(request, requests)
                for category in range(6):
                    response = min(width, max(0, category - request*width))
                    self.assertLess(response, replies)
                    self.assertEqual(response < threshold - request*width,
                                     category < threshold)

    def test_witnesses_and_disjoint_separating_truth_tables(self):
        witnesses = []
        for i, target in enumerate(TARGETS):
            row = {}
            for j in range(i, len(AGES)):
                age = AGES[j]
                suffix = (int(j == i), int(i != 0), 1)
                prefix, err = find_witness(age, suffix, target)
                word = prefix + suffix
                self.assertEqual((len(word), word[-3:]), (age, suffix))
                self.assertTrue(all(b in (0, 1) for b in word))
                self.assertLessEqual(abs(err), EPS)
                self.assertEqual(run(word, err), target)
                row[j] = suffix
            witnesses.append(row)

        tables = tuple(product((0, 1), repeat=len(AGES)))
        self.assertEqual(len(tables), 64)
        separators = []
        for i, row in enumerate(witnesses):
            conflicts = [(a, b) for a, b in combinations(row, 2) if row[a] != row[b]]
            self.assertEqual(conflicts, [(i, j) for j in range(i + 1, len(AGES))])
            sep = {q for q in tables if all(q[a] != q[b] for a, b in conflicts)}
            self.assertEqual(len(sep), 2 ** (i + 1))
            separators.append(sep)

        for a, b in combinations(separators, 2):
            self.assertTrue(a.isdisjoint(b))
        self.assertEqual(set(tables) - set().union(*separators), {(0,) * 6, (1,) * 6})


if __name__ == "__main__":
    unittest.main()
