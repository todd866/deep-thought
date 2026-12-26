"""Check readiness from the transition table without trusting its state names."""

from collections import Counter
from math import comb
import unittest

from atlas.repair_access import relative_gate, universal_gate, waiting_times
from atlas.repair_entry import entry_cost, return_gate


def discover(gate, phase, n, period, r, relative):
    """Test every candidate with all admissible input words, including 0 flips."""
    candidates = {y for (flag, _), y in gate.items() if flag and not y[0]}

    def valid(x):
        origin = phase(x[1])
        if not relative and origin != 0:
            return False
        layer = {(x, 0)}
        for t in range(1, n + 1):
            layer = {(gate[f ^ flip, h], used + flip)
                     for (f, h), used in layer for flip in (False, True) if used + flip <= r}
            if any(bit or phase(z) != (origin + t) % period for (bit, z), _ in layer):
                return False
        return True

    return {x for x in candidates if valid(x)}


class AccessTests(unittest.TestCase):
    def test_shared_origin(self):
        for n in range(1, 7):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    b, gate = universal_gate(n, period, r)
                    targets = discover(gate, lambda h: h[0] % period, n, period, r, False)
                    self.assertEqual(targets, {(False, b)})
                    waits = waiting_times(gate, targets)
                    self.assertEqual(sorted(waits.values()), list(range(2 * entry_cost(n, period, r))))
                    self.assertEqual(set(waits), set(gate))

    def test_relative_origin(self):
        for n in range(1, 6):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    expected, gate = relative_gate(n, period, r)
                    seen = discover(gate, lambda h: h[1], n, period, r, True)
                    self.assertEqual(seen, expected)
                    waits = waiting_times(gate, seen)
                    length = 2 * sum(comb(n, i) for i in range(min(r+1, n)+1))
                    self.assertEqual(Counter(waits.values()), dict.fromkeys(range(length), period))
                    self.assertEqual(len(waits), len(gate))

    def test_origin_matters(self):
        targets, gate = relative_gate(2, 2, 1)
        fixed = discover(gate, lambda h: h[1], 2, 2, 1, False)
        self.assertEqual((len(gate), len(targets), len(fixed)), (16, 2, 1))
        self.assertEqual(2 * entry_cost(2, 2, 1), 10)

    def test_28_updates(self):
        b, fast = return_gate(28, 4, 1)
        a, broad = universal_gate(28, 4, 1)
        self.assertEqual(a, b)
        self.assertEqual(set(fast), set(broad))
        self.assertTrue(all(fast[x] == broad[x] for x in fast if not fast[x][0]))
        for gate, size in [(fast, 30), (broad, 820)]:
            starts = discover(gate, lambda h: h[0] % 4, 28, 4, 1, False)
            self.assertEqual(starts, {(False, b)})
            waits = waiting_times(gate, starts)
            self.assertEqual(sorted(waits.values()), list(range(size)))
            self.assertEqual(sum(t < 30 for t in waits.values()), 30)
            self.assertEqual(waits[gate[False, b]] + 1, size)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            waiting_times({0: 1, 1: 1}, {1})
        with self.assertRaises(ValueError):
            waiting_times({0: 1, 1: 0}, {2})
        with self.assertRaises(ValueError):
            relative_gate(2, 3, 1)
