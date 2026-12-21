"""Window endpoint bounds for the parity-boundary zero-input reader."""
import unittest
from collections import Counter
from fractions import Fraction
from itertools import product

from atlas.test_parity_boundary import step


def reading(state):
    phase, word = state
    return 0 if phase else word[0]


def trace(state, length):
    out = []
    s = state
    for _ in range(length):
        out.append(reading(s))
        s = step(s, 0)
    return tuple(out)


def flip_word(state):
    phase, word = state
    return phase, (word[0] ^ 1,) + word[1:]


def probability(row, j, first, counts):
    if first:
        parent = row[1:j+1]
        child = row[:j+1]
    else:
        parent = row[-j-1:-1]
        child = row[-j-1:]
    return Fraction(counts[j+1][child], counts[j][parent])


class WindowBound(unittest.TestCase):
    def test_endpoints(self):
        for d in range(1, 6):
            n = 2 * d
            states = tuple(product(range(2), product(range(2), repeat=d)))
            words = {s: trace(s, n) for s in states}
            counts = [Counter(w[:j] for w in words.values()) for j in range(n+1)]
            for j in range(n+1):
                for i in range(n-j+1):
                    self.assertEqual(Counter(w[i:i+j] for w in words.values()), counts[j])
            for s, row in words.items():
                partner = words[flip_word(s)]
                self.assertEqual(row[1:-1], partner[1:-1])
                self.assertNotEqual(row[0] ^ row[-1], partner[0] ^ partner[-1])
                self.assertLessEqual(2*counts[n][row], counts[n-2][row[1:-1]])
                for j in range(n-1):
                    value = Fraction(1)
                    for w, first in product((row, partner), (True, False)):
                        value *= probability(w, j, first, counts)
                    self.assertLessEqual(value, Fraction(1, 4))
                    if j == 0:
                        self.assertLess(value, Fraction(1, 4))


if __name__ == "__main__":
    unittest.main()
