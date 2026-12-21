from collections import Counter
from itertools import combinations, permutations, product
import unittest

from atlas.record_order import audit


class RecordOrder(unittest.TestCase):
    def test_all_three_event_families(self):
        events = range(3)
        subsets = [frozenset(s) for k in range(4) for s in combinations(events, k)]
        for flags in product(range(2), repeat=8):
            family = {s for flag, s in zip(flags, subsets) if flag}
            result = audit(events, family)
            predicted = {s for s in subsets if all(i in s or j not in s
                                                   for i, j in result.needs)}
            self.assertEqual(result.missing is None, predicted == family)
            if result.missing is not None:
                self.assertIn(result.missing, predicted - family)
            if result.witnesses:
                a, b = result.witnesses
                self.assertIn(a, family)
                self.assertIn(b, family)
                self.assertEqual(result.missing, a | b if result.reason == "union" else a & b)

    def test_missing_prefix(self):
        for n in range(2, 7):
            for length in range(1, n):
                bad = set(range(length))
                valid = [p for p in permutations(range(n)) if set(p[:length]) != bad]
                for omitted in range(n):
                    projected = {tuple(x for x in p if x != omitted) for p in valid}
                    self.assertEqual(projected, set(permutations(set(range(n)) - {omitted})))

    def test_indistinguishable_frequencies(self):
        for n in range(1, 9):
            families = [[], []]
            for bits in product(range(2), repeat=n):
                order = tuple(2*i+(b ^ j) for i, b in enumerate(bits) for j in range(2))
                families[sum(bits) % 2].append(order)
            self.assertTrue(set(families[0]).isdisjoint(families[1]))
            for omitted in range(2*n):
                a, b = [Counter(tuple(x for x in order if x != omitted) for order in family)
                        for family in families]
                self.assertEqual(a, b)
