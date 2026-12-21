"""Count traces and conditional multiplicities for the fixed height sensor."""
import unittest
from collections import Counter
from itertools import product
from atlas.test_slip_cascade import obs, step


def read(x):
    wire = [0]*(2*len(x)+1)
    bits = []
    for t in range(2*len(x)):
        x = step(x, t, True)
        wire = wire[1:]+wire[:1]
        for j, h in enumerate(obs(x)):
            wire[j] ^= h in (1, 5, 6)
        bits.append(wire[0])
    return tuple(bits)


class Capacity(unittest.TestCase):
    def test_all_preparations(self):
        for n in range(1, 7):
            counts = Counter()
            joint = set()
            for x in product((2, 5, 9, 12), repeat=n):
                word = read(x)
                for t in range(1, 2*n, 2):
                    expected = int(t < n and obs(x)[t] == 5)
                    self.assertEqual(word[t] ^ word[t-1], expected)
                counts[word] += 1
                joint.add((word, obs(x)[::2]))
            self.assertEqual(len(joint), 4**n)
            self.assertEqual(len(counts), 2**(n+n//2))
            self.assertEqual(set(counts.values()), {2**(n-n//2)})
