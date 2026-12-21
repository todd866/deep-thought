"""Independent recurrence checks and counterexamples for the hypotheses."""
from itertools import permutations, product
from math import lcm
import unittest


def letters(t):
    # Parity of the 3-adic valuation of t+1. Every site has a finite
    # witness modulo a power of three, but no fixed power handles all sites.
    x = t+1
    depth = 0
    while x % 3 == 0:
        depth += 1
        x //= 3
    return depth % 2


def trace(row, actions, y=0):
    out = []
    for c in row:
        out.append((c, y))
        y = actions[c][y]
    return out


class LocalReturn(unittest.TestCase):
    def test_joint_prefix(self):
        for n in range(1, 5):
            for row in product(range(2), repeat=n):
                for actions in product(permutations(range(3)), repeat=2):
                    path = trace(row*10, actions)
                    self.assertTrue(any(path[i:i+2*n] == path[:2*n]
                                        for i in range(n, 3*n+1, n)))

    def test_depth_increases(self):
        row = [letters(t) for t in range(3**9)]
        for k in range(1, 8):
            p = 3**k
            self.assertEqual(row[:p-1], row[p:2*p-1])
            self.assertNotEqual(row[p-1], row[3*p-1])
        for actions in product(permutations(range(3)), repeat=2):
            path = trace(row, actions)
            for n in (4, 17, 50):
                offsets = [j for j in range(len(row)-n+1) if row[j:j+n] == row[:n]]
                self.assertTrue(any(j >= 10000 and path[j:j+n] == path[:n] for j in offsets))

    def test_nonlocal_and_finite(self):
        p = 1
        for i in range(1, 16):
            p = lcm(p, 2*i-1)
            self.assertTrue(all(p % (2*j+1) == 0 for j in range(i)))
            self.assertNotEqual(p % (2*p+1), 0)
            # The finite all-zero detector fires again after p steps.
            self.assertEqual((0,1,0), tuple(((t+p-1)//p) % 2 for t in (0,p,p+1)))

    def test_reversibility_and_finiteness_matter(self):
        latch = trace([0]*20, [(1,1)])
        self.assertNotIn(latch[0], latch[1:])
        # The unbounded integer shift is bijective with inverse x -> x-1.
        x = 0
        history = []
        for _ in range(20):
            history.append(x != 0)
            x += 1
        self.assertEqual(history, [False]+[True]*19)
        for value in reversed(history):
            x -= 1
            self.assertEqual(x != 0, value)
        self.assertEqual(x, 0)
