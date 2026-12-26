from collections import Counter
from itertools import permutations, product
from math import factorial
import unittest
from test_peak_memory import words
from test_peak_starts import machine


def passes(u, d, n):
    # Give each possible launch its own arbitrary passive readout.
    for b in range(len(u)):
        top, dip = {b}, set()
        for _ in range(n):
            top, dip = top | {u[x] for x in top | dip}, dip | {d[x] for x in top}
            if top & dip:
                return False
    return True


class PassiveClock(unittest.TestCase):
    def test_two(self):
        for size in range(1, 7):
            witness = next(((u, d) for u, d in product(permutations(range(size)), repeat=2)
                            if passes(u, d, 2)), None)
            self.assertEqual(witness is not None, size == 6)

    def test_snapshots(self):
        for n in range(4):
            states, up, down = machine(n)
            m = len(states)
            tables = list(permutations(sorted(states)))
            self.assertEqual(len(tables), factorial(m))
            for path in words(n):
                counts, slots = Counter(), Counter()
                for table in tables:
                    a = table.index(0)
                    slots[a] += 1
                    peak = True
                    for c in path:
                        self.assertEqual(table[a] % 2 == 0, peak)
                        nxt = tuple((up if c == '+' else down)[v] for v in table)
                        self.assertEqual(nxt == tuple(up[v] for v in table), c == '+')
                        table, peak = nxt, c == '+'
                    self.assertEqual(table[a] % 2 == 0, peak)
                    counts[table] += 1
                self.assertEqual(counts, Counter(tables))
                self.assertEqual(slots, Counter({a: factorial(m-1) for a in range(m)}))


if __name__ == '__main__':
    unittest.main()
