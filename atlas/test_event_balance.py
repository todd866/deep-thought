"""Finite controls for event balance and instruction order."""
import unittest
from random import Random


class EventBalanceTest(unittest.TestCase):
    def test_cuts_and_omitted_symbols(self):
        rng = Random(392)
        for _ in range(500):
            word = [rng.randrange(4) for _ in range(rng.randrange(1, 24))]
            g = [rng.randrange(4) for _ in range(4)]
            edges = list(zip(word, word[1:] + word[:1]))
            active = [edge for edge in edges if rng.randrange(2)]
            # Repeated edges can have different flags. Subtract their counts.
            leak = sum(a != b for a, b in edges) - sum(a != b for a, b in active)
            errors = sum(g[a] != b for a, b in active)
            self.assertLessEqual(sum(a not in g for a, _ in active), leak + errors)
            for mask in range(16):
                diff = sum(((mask >> a) & 1) - ((mask >> b) & 1) for a, b in active)
                self.assertLessEqual(abs(diff), leak)

    def test_reset_accounting(self):
        for active_reload in (True, False):
            edges = [(1, 0, True), (0, 1, active_reload)] * 99 + [(1, 0, True)]
            self.assertEqual(sum(a * flag for a, _, flag in edges), 100)
            errors = sum(flag and b != 0 for _, b, flag in edges)
            leaks = sum(not flag and a != b for a, b, flag in edges)
            self.assertEqual((errors, leaks), (99, 0) if active_reload else (0, 99))

    def test_order_survives_holds(self):
        def run(word):
            s = 0
            for gate in word:
                if gate is not None:
                    s = gate[s]
            return s

        a, b = (1, 0, 2), (0, 2, 1)
        for gap in (0, 1, 11, 10000):
            holds = [None] * gap
            self.assertEqual(run([a] + holds + [b]), 2)
            self.assertEqual(run([b] + holds + [a]), 1)


class PathTest(unittest.TestCase):
    def test_every_short_binary_path(self):
        from itertools import product
        for g in product(range(2), repeat=2):
            for word in product(range(2), repeat=6):
                for flags in product((False, True), repeat=5):
                    uses = faults = 0
                    for a, b, event in zip(word, word[1:], flags):
                        uses += event and a not in g
                        faults += b != (g[a] if event else a)
                    self.assertLessEqual(uses + (word[-1] not in g),
                                         faults + (word[0] not in g))
