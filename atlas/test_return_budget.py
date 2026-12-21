"""Finite witnesses for the two first-return bounds."""
import unittest


def first_return(cycle, start, events):
    pos = cycle.index(start)
    for i in range(1, len(cycle) + 1):
        state = cycle[(pos + i) % len(cycle)]
        if state in events:
            return i, state
    raise AssertionError("no return")


class ReturnBudget(unittest.TestCase):
    def test_known_start(self):
        for k in range(1, 65):
            hidden = list(range(2, k + 1))
            for c in range(1, k + 1):
                cycle = [0, *hidden[:c-1], 1, *hidden[c-1:]]
                self.assertEqual(sorted(cycle), list(range(k + 1)))
                self.assertEqual(first_return(cycle, 0, {0, 1}), (c, 1))
                self.assertEqual(first_return(cycle, 1, {0, 1}), (k + 1 - c, 0))

    def test_duration_only(self):
        for k in range(1, 65):
            for c in range(1, k + 1):
                # All unused states are fixed points outside the section.
                self.assertEqual(first_return(list(range(c)), 0, {0}), (c, 0))
