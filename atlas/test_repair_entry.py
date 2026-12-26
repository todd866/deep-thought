"""Independent search through small partial permutations, then concrete cycles."""

import unittest

from atlas.repair_clock import cost
from atlas.repair_entry import delay_cost, entry_cost, return_gate


def search(n, period, r):
    """Enumerate every reachable corrected graph up to state names.

    Each discovered state except the initial state already has a unique
    incoming edge. Every new edge must therefore reach either a new state
    or the initial state. Unused edges complete to any bijection.
    """
    words = [(t, w) for t in range(1, n + 1) for w in range(1 << t)
             if w.bit_count() <= r]

    def visit(index, size, ends, edges, prior):
        if index == len(words):
            # If none of the required edges targets the blank, choose a
            # spare true-bit source, if available, for its incoming edge.
            entry = prior == 1 or (prior is None and
                                    any((1, x) not in edges for x in range(size)))
            yield size, entry, ends[period, 0] != 0
            return
        t, w = words[index]
        src = w & 1, ends[t - 1, w >> 1]
        if src in edges:
            yield from visit(index + 1, size, {**ends, (t, w): edges[src]}, edges, prior)
            return
        if prior is None and t % period == 0:
            yield from visit(index + 1, size, {**ends, (t, w): 0}, {**edges, src: 0}, src[0])
        yield from visit(index + 1, size + 1, {**ends, (t, w): size},
                         {**edges, src: size}, prior)

    # A forced edge has a compatible phase because its source has a
    # fixed phase and every occurrence advances the phase by one.
    return list(visit(0, 1, {(0, 0): 0}, {}, None))


class EntryTests(unittest.TestCase):
    def test_all_small_costs(self):
        for n in range(1, 6):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    results = search(n, period, r)
                    self.assertEqual(min(m for m, _, _ in results), cost(n, period, r))
                    self.assertEqual(min(m for m, entry, _ in results if entry),
                                     entry_cost(n, period, r))
                    self.assertEqual(min(m for m, _, late in results if late),
                                     delay_cost(n, period, r))

    def test_legal_runs_and_fastest_return(self):
        for n in range(1, 7):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    b, gate = return_gate(n, period, r)
                    self.assertEqual(len(gate), 2 * entry_cost(n, period, r))
                    self.assertEqual(set(gate), set(gate.values()))
                    for w in range(1 << n):
                        if w.bit_count() > r:
                            continue
                        x = False, b
                        for j in range(n):
                            f, h = x
                            x = gate[f ^ bool(w & (1 << (n - j - 1))), h]
                            self.assertFalse(x[0])
                            self.assertEqual(x[1][0] % period, (j + 1) % period)
                    x = False, b
                    for _ in range(n):
                        x = gate[x]
                        self.assertFalse(x[0])
                        self.assertNotEqual(x[1], b)
                    self.assertTrue(gate[x][0])
                    self.assertEqual(gate[gate[x]], (False, b))

    def test_same_visible_clock(self):
        self.assertEqual([f(28, 4, 1) for f in (cost, delay_cost, entry_cost)],
                         [110, 204, 410])
        b, gate = return_gate(28, 4, 1)
        x = False, b
        for _ in range(3):
            x = gate[x]
        self.assertNotEqual(gate[x], (False, b))
        self.assertEqual(gate[True, x[1]], (False, b))

    def test_other_branch_can_win(self):
        # For two phases and one flip in four steps, two laps need
        # 5 + 4 + 3 + 2 states, while the mismatch route needs 9 + 3.
        self.assertEqual(cost(4, 4, 1), 14)
        self.assertEqual(delay_cost(4, 2, 1), 12)
        self.assertEqual(entry_cost(4, 2, 1), 12)
        # With unconstrained flips in three steps the two phase classes
        # already need 8 + 4 states and the entry surcharge vanishes.
        self.assertEqual(delay_cost(3, 2, 3), 12)
        self.assertEqual(entry_cost(3, 2, 3), 12)
