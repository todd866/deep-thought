"""Check every small schedule, including nonzero padding and arbitrary completions."""

import unittest

from atlas.repair_clock import cost, device


def trial(gate, blank, n, period, word):
    flag, h = False, blank
    if h[0] != n % period:
        return None
    for k in reversed(range(n)):
        flag, h = gate[flag ^ bool(word & (1 << k)), h]
        if flag or h[0] != k % period:
            return None
    return gate[False, h][0]


def enumerate_gates(n, period, r):
    """Backtrack through all possible corrected edges up to state renaming.

    Assign a label on first visit. An earlier state can be reused only
    if its phase agrees and it has no conflicting incoming edge.
    """
    limit = cost(n, period, r)
    words = [(t, m) for t in range(1, n + 1) for m in range(1 << t)
             if m.bit_count() <= r]
    blank = n % period, 0

    def visit(index, states, ends, edges):
        if index == len(words):
            assert len(states) == len(edges) == limit
            # Every unspecified edge must produce a mismatch.
            yield tuple(m for (t, m), h in ends.items() if t == n and (0, h) in edges)
            return
        t, m = words[index]
        source = m & 1, ends[t - 1, m >> 1]
        phase = (n - t) % period
        if source in edges:
            choices = [edges[source]]
        else:
            choices = [h for h in states if h not in edges.values()]
            if len(states) < limit:
                choices.append((phase, len(states)))
        for h in choices:
            if h[0] == phase:
                yield from visit(index + 1, states | {h}, {**ends, (t, m): h},
                                 {**edges, source: h})

    yield from visit(0, {blank}, {(0, 0): blank}, {})


class RepairClockTest(unittest.TestCase):
    def test_templates(self):
        for n in range(1, 6):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    for pad in range(1 << period):
                        if pad.bit_count() > max(0, r - n + period):
                            with self.assertRaises(ValueError):
                                device(n, period, r, pad)
                            continue
                        b, gate = device(n, period, r, pad)
                        self.assertEqual(set(gate), set(gate.values()))
                        self.assertEqual(len(gate), 2 * cost(n, period, r))
                        masks = [m for m in range(1 << n) if m.bit_count() <= r]
                        for m in masks:
                            self.assertIs(trial(gate, b, n, period, m),
                                          m >> (n - period) != pad)
                        valid = [h for flag, h in gate if not flag and
                                 all(trial(gate, h, n, period, m) is not None for m in masks)]
                        self.assertEqual(valid, [b])
                        if r <= n - period:
                            x = False, b
                            cycle = set()
                            for _ in range(period):
                                cycle.add(x)
                                x = gate[x]
                            self.assertEqual(len(cycle), period)
                            self.assertEqual(x, (False, b))
                            self.assertFalse(any(gate[y] in cycle for y in gate if y not in cycle))

    def test_all_small_designs(self):
        for n in range(1, 5):
            for period in range(1, n + 1):
                for r in range(n + 1):
                    predictions = [tuple(m for m in range(1 << n)
                                         if m.bit_count() <= r and m >> (n - period) == pad)
                                   for pad in range(1 << period)
                                   if pad.bit_count() <= max(0, r - n + period)]
                    self.assertCountEqual(enumerate_gates(n, period, r), predictions)

    def test_28_ticks(self):
        self.assertEqual(cost(28, 4, 1), 110)
        b, gate = device(28, 4, 1)
        for tick in range(1, 29):
            self.assertIs(trial(gate, b, 28, 4, 1 << (28 - tick)), tick <= 4)
        self.assertEqual(cost(28, 1, 1), 29)
        self.assertEqual(cost(28, 28, 1), 434)

    def test_boundary(self):
        # A flip in the first block can now be indistinguishable from padding.
        b, gate = device(4, 2, 3, 1)
        self.assertIs(trial(gate, b, 4, 2, 0), True)
        self.assertIs(trial(gate, b, 4, 2, 0b0100), False)
        for args in ((0, 1, 0), (4, 0, 2), (4, 5, 1), (4, 2, -1), (4, 2, 2, 1)):
            with self.assertRaises(ValueError):
                device(*args)
