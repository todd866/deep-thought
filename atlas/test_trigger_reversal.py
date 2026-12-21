"""Exact counts over every phase of both orientations of a cyclic word."""
from collections import Counter
from itertools import product
import unittest


class TriggerReversal(unittest.TestCase):
    def test_clock(self):
        for period in range(2, 20):
            for lag in range(3 * period):
                clip = tuple(i % period == 0 for i in range(lag + 1))
                self.assertEqual(clip == clip[::-1], lag % period == 0)

    def test_all_triggers_on_cycles(self):
        for size in range(1, 8):
            for word in product(range(2), repeat=size):
                for lag in range(size + 1):
                    raw = Counter((s * 2)[i:i + lag + 1]
                                  for s in (word, word[::-1]) for i in range(size))
                    self.assertEqual(raw, Counter({w[::-1]: k for w, k in raw.items()}))
                    accepted = Counter({w: k for w, k in raw.items() if w[0]})
                    both = Counter({w: k for w, k in accepted.items() if w[-1]})
                    self.assertEqual(both, Counter({w[::-1]: k for w, k in both.items()}))
                    best = sum(max(accepted[w], accepted[w[::-1]]) for w in raw)
                    self.assertEqual(best, 2 * sum(accepted.values()) - sum(both.values()))

    def test_soft_selection_against_every_classifier(self):
        # Unnormalised symmetric base masses for 00, 01, 10, 11.
        # Acceptance weights 0, 1, 2 are in units of one half.
        from itertools import product
        base = (3, 2, 2, 1)
        reverse = (0, 2, 1, 3)
        for weights in product(range(3), repeat=4):
            mass = [p * g for p, g in zip(base, weights)]

            def correct(decision):
                return sum(mass[i] * (decision[i] + 1 - decision[j])
                           for i, j in enumerate(reverse))

            choose = [weights[i] >= weights[j] for i, j in enumerate(reverse)]
            best = max(map(correct, product(range(2), repeat=4)))
            self.assertEqual(correct(choose), best)
            self.assertEqual(best, sum(base[i] * max(weights[i], weights[j])
                                       for i, j in enumerate(reverse)))
