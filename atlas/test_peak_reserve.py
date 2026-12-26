"""Exact joint counts, independent of floating point entropy checks."""
from collections import Counter
from math import log2
import unittest
from test_peak_starts import machine, ready
from test_peak_memory import words


class PeakReserve(unittest.TestCase):
    def test_correlated_launch(self):
        for n in range(11):
            states, up, down = machine(n)
            labels = sorted(states)
            m = len(labels)
            index = dict(zip(labels, range(m)))
            self.assertEqual(ready(n, states, up, down, {s for s in states if s%2 == 0}), {0})
            joint = {}
            for path in words(n):
                second = []
                for a in range(m):
                    b = a
                    for sign in path:
                        state = labels[(b-a) % m]
                        step = up if sign == '+' else down
                        b = (a + index[step[state]]) % m
                    self.assertNotIn((a, b), joint)
                    joint[a, b] = path
                    second.append(b)
                self.assertEqual(sorted(second), list(range(m)))
            self.assertEqual(len(joint), m*m)
            self.assertEqual(set(Counter(joint.values()).values()), {m})

    def test_biased_input(self):
        for n in range(1, 10):
            states, up, down = machine(n)
            m = len(states)
            index = dict(zip(sorted(states), range(m)))
            counts = Counter()
            total = 0
            for weight, path in enumerate(words(n), 1):
                x = 0
                for sign in path:
                    x = (up if sign == '+' else down)[x]
                for a in range(m):
                    counts[a, (a+index[x]) % m] += weight
                total += weight
            self.assertEqual(len(counts), m*m)
            self.assertTrue(all(sum(counts[a,b] for a in range(m)) == total for b in range(m)))
            h = -sum(i/total*log2(i/total) for i in range(1, m+1))
            info = sum(v/(total*m)*log2(v*m/total) for v in counts.values())
            self.assertAlmostEqual(info + h, log2(m), places=10)


if __name__ == '__main__':
    unittest.main()
