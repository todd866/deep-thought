"""Direct simulation, with no potential or entropy assumptions."""
import unittest
from collections import Counter
from itertools import product, permutations


def step(state, a):
    phase, word = state
    if phase:
        word = word[-1:] + word[:-1]
    return 1-phase, (word[0] ^ a,) + word[1:]


def evaluate(state, bits):
    parity = 0
    for a, b in zip(bits, bits[1:]):
        state = step(state, a)
        phase, word = state
        guess = b if phase else word[0]
        parity ^= guess ^ a ^ b
    return parity


def balanced(words):
    counts = Counter()
    for w in words:
        counts[w[1:-1]] += 1 if w[0] == w[-1] else -1
    return not any(counts.values())


class Boundary(unittest.TestCase):
    def test_alternating(self):
        for k in range(1, 6):
            states = tuple(product(range(2), product(range(2), repeat=k)))
            for a in range(2):
                self.assertEqual({step(s, a) for s in states}, set(states))
            for s in states:
                label = sum(s[1]) % 2
                for x in product(range(2), repeat=2*k):
                    self.assertEqual(evaluate(s, x+(0,)), label)
                    self.assertEqual(evaluate(s, x+(1,)), label ^ (1-s[0]))

    def test_middle(self):
        for k in range(1, 8):
            words = []
            for s in product(range(2), product(range(2), repeat=k)):
                w = []
                for _ in range(2*k):
                    w.append(0 if s[0] else s[1][0])
                    s = step(s, 0)
                words.append(tuple(w))
            self.assertTrue(balanced(words))

    def test_no_smaller_four_step_machine(self):
        # Balance needs an even state count. The number of endpoint
        # disagreements is even on cycles, so the count is divisible by four.
        for p in permutations(range(4)):
            for f in product(range(2), repeat=4):
                self.assertFalse(balanced((f[i], f[p[i]], f[p[p[i]]], f[p[p[p[i]]]])
                                          for i in range(4)))


if __name__ == "__main__":
    unittest.main()
