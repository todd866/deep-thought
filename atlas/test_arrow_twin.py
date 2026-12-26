"""Stationary bit-level laws, counted independently of the Lean register proof."""
from collections import Counter
from itertools import product
import unittest

WORDS = ('01011100010', '011011100010')


def states(m):
    return product(range(2), repeat=m+1)


def step(s):
    p, x, *xs = s
    return (1-x, *xs, x ^ p)


def clock(s):
    return (s[0]+s[1:].count(0)) % 2


def machine(m, n):
    counts = Counter()
    for s in states(m):
        w = WORDS[s[1]]
        bits = w
        while len(bits) < n+len(w)-1:
            s = step(s)
            bits += WORDS[s[1]]
        for j in range(len(w)):
            counts[bits[j:j+n]] += 1
    return counts


def independent(m, n):
    counts = Counter()
    for choices in product(range(2), repeat=m+1):
        bits = ''.join(WORDS[i] for i in choices)
        for j in range(len(WORDS[choices[0]])):
            assert len(bits)-j >= n
            counts[bits[j:j+n]] += 1
    return counts


class Twin(unittest.TestCase):
    def test_phase(self):
        for m in range(1, 10):
            self.assertEqual(set(map(step, states(m))), set(states(m)))
            for s in states(m):
                self.assertEqual(clock(step(s)), clock(s) ^ (len(WORDS[s[1]]) % 2))
                t = s
                for _ in range(m):
                    t = step(t)
                self.assertEqual(s[1] ^ t[1], s[0])

    def test_equal_laws(self):
        for m in range(1, 10):
            n = 11*m+1
            a = machine(m, n)
            self.assertEqual(sum(a.values()), 23*2**m)
            self.assertEqual(a, independent(m, n))

    def test_eventual_difference(self):
        for m in range(1, 7):
            n = 12*(m+2)+10
            self.assertNotEqual(machine(m, n), independent(m+4, n))


if __name__ == '__main__':
    unittest.main()
