"""Rational distribution over all retry counts, summing periodic tails."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest


def move(p, f):
    out = defaultdict(F)
    for s, weight in p.items():
        out[f(s)] += weight
    return dict(out)


def mix(p, f):
    out = defaultdict(F)
    for s, weight in p.items():
        visited = {}
        while s not in visited:
            visited[s] = len(visited)
            s = f(s)
        period = len(visited)-visited[s]
        for x, j in visited.items():
            scale = 1 if j < visited[s] else 1/(1-F(1, 2**period))
            out[x] += weight * scale / 2**(j+1)
    return dict(out)


def drop(s, correct):
    # Reply always echoes one. Tag is the head of the internal stack.
    t, *tail = s
    if correct and tail:
        tail[0] ^= 1 ^ t
    return tuple(tail)


class QueueLaw(unittest.TestCase):
    def test_infinite_tail(self):
        f = {0: 1, 1: 2, 2: 1}.__getitem__
        self.assertEqual(mix({0: F(1)}, f), {0: F(1, 2), 1: F(1, 3), 2: F(1, 6)})

    def test_controllers(self):
        for correct in (True, False):
            p = {(1,): F(1)}
            for n in range(1, 10):
                enter = move(p, lambda s: (0,)+s)
                p = mix(enter, lambda s: (1,)+drop(s, correct))
                final = move(p, lambda s: drop(s, correct))
                self.assertEqual(sum(p.values()), 1)
                self.assertEqual(sum(final.values()), 1)
                self.assertLessEqual(max(p.values()), F(1, 2**n))
                self.assertLessEqual(max(final.values()), F(1, 2**(n-1)))
                if correct:
                    for law, length, parity in ((p, n+1, 1), (final, n, 0)):
                        expected = {s: F(1, 2**(length-1)) for s in product(range(2), repeat=length)
                                    if sum(s) % 2 == parity}
                        self.assertEqual(law, expected)


if __name__ == '__main__':
    unittest.main()
