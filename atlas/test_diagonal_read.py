"""Exhaust the moving readout and the simultaneous pipeline separately."""
from itertools import product
import unittest

from test_relay_stream import step


class DiagonalTest(unittest.TestCase):
    def test_all_starts(self):
        for k in range(1, 9):
            seen, inputs, collisions = set(), set(), set()
            for start in product(range(3), repeat=k):
                x = start
                word = []
                for i in range(k):
                    word.append(x[i])
                    x = step(x)
                seen.add(tuple(word))
                inputs.add(tuple(v == 1 for v in word))
                passes = word.count(1)
                goal = start == (1,)*k
                self.assertEqual(passes == k, goal)
                self.assertEqual(passes % (k+1) == k, goal)
                if not goal:
                    collisions.update(m for m in range(1, k+1) if passes % m == k % m)
            self.assertEqual(len(seen), 3**k)
            self.assertEqual(len(inputs), 2**k)
            self.assertEqual(collisions, set(range(1, k+1)))

    def test_overlap(self):
        for k in range(1, 9):
            x, previous = (0,)*k, [False]*k
            hits = []
            for t in range(2*3**k+k-1):
                previous = [v == 1 and (i == 0 or previous[i-1]) for i,v in enumerate(x)]
                if previous[-1]:
                    hits.append(t)
                x = step(x)
            self.assertEqual(hits, [3**k//2 + k-1 + j*3**k for j in range(2)])


if __name__ == "__main__":
    unittest.main()
