"""Explore all reachable visible queues and controller states."""
import unittest
from collections import defaultdict
from itertools import product


def write(s, a):
    return (a ^ s[-1],)+s[:-1]


def finish(s, a, t):
    popped = s[1:] + (s[0] ^ t,)
    return (popped[0] ^ a ^ t,) + popped[1:]


class HiddenQueue(unittest.TestCase):
    def test_permutations(self):
        for d in range(1, 8):
            states = set(product(range(2), repeat=d))
            for a in range(2):
                self.assertEqual({write(s, a) for s in states}, states)
                for t in range(2):
                    self.assertEqual({finish(s, a, t) for s in states}, states)

    def test_reachable(self):
        for d in range(2, 8):
            todo = [((), (0,)*d)]
            reached = defaultdict(set)
            while todo:
                q, s = todo.pop()
                if s in reached[q]:
                    continue
                reached[q].add(s)
                self.assertEqual(sum(s) % 2, sum(q) % 2)
                self.assertFalse(any(s[len(q):]))
                if len(q) < d:
                    for a in range(2):
                        u = write(s, a)
                        self.assertEqual(u[0], a)
                        todo.append(((a,)+q, u))
                else:
                    self.assertEqual(s[0], q[0])
                for i, a in enumerate(q):
                    todo.append((q[:i]+q[i+1:], finish(s, a, s[0])))
            self.assertEqual(len(reached), 2**(d+1)-1)
            for n in range(1, d+1):
                bound = 2**(n-1-(n == d))
                self.assertEqual(len(reached[(0,)*n]), bound)
                self.assertTrue(all(len(v) <= bound for q, v in reached.items() if len(q) == n))


if __name__ == "__main__":
    unittest.main()
