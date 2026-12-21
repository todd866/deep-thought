"""Independent enumeration using the chain's numerical phase update."""
import unittest
from itertools import product
from collections import Counter
from atlas.test_slip_cascade import step, obs


def stream(state, k):
    out = []
    for t in range(k):
        state = step(state, t, True)
        out.append(sum(h in (1, 6) for h in obs(state)) % 2)
    return tuple(out)


class Parity(unittest.TestCase):
    def test_code_and_hidden_heights(self):
        for n in range(1, 7):
            words = {}
            counts = Counter()
            for x in product((2, 5, 9, 12), repeat=n):
                bits = tuple(p in (12, 5) for p in x)
                y = stream(x, 2*n+3)
                counts[y[:n]] += 1
                self.assertEqual(words.setdefault(bits, y), y)
            self.assertEqual(len(counts), 2**n)
            self.assertEqual(set(counts.values()), {2**n})
            for k in range(n+1):
                prefixes = {(b[:k], y[:k]) for b, y in words.items()}
                self.assertEqual(len(prefixes), 2**k)
                self.assertEqual(len({y for _, y in prefixes}), 2**k)

    def test_large_chain(self):
        n = 100
        x = tuple((2, 5, 12, 9, 12)[i%5] for i in range(n))
        y = stream(x, n)
        self.assertEqual(y, stream(tuple((p+7)%14 for p in x), n))
        for i in (0, 1, 38, 75, 99):
            z = stream(x[:i]+(14-x[i],)+x[i+1:], n)
            self.assertEqual(y[:i], z[:i])
            self.assertNotEqual(y[i], z[i])
