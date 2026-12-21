"""Phase observations made only on detector changes."""
from itertools import product
import unittest
from atlas.test_slip_events import records


class Dial(unittest.TestCase):
    def test_periods_and_shift(self):
        for n in range(1, 7):
            groups = [set() for _ in range(2*n+1)]
            for word, _ in records(n, (0, 1)*n+(0,)):
                groups[len(word)].add(word)
            for k, words in enumerate(groups):
                for p in range(1, 2*n+2):
                    tags = {tuple(t % p for t in word) for word in words}
                    self.assertEqual(len(tags) == len(words), k == 0 or p > 2*n-k)
                if 0 < k < 2*n:
                    self.assertIn(tuple(range(k)), words)
                    self.assertIn(tuple(range(1, k+1)), words)

    def test_nonperiodic_labels(self):
        n = 3
        groups = [set() for _ in range(2*n+1)]
        for word, _ in records(n, (1,)*(2*n+1)):
            groups[len(word)].add(word)
        for tag in product(range(3), repeat=2*n):
            for k, words in enumerate(groups):
                width = 2*n-k+1
                distinct = all(len(set(tag[i:i+width])) == width for i in range(k))
                obs = {tuple(tag[t] for t in word) for word in words}
                self.assertEqual(len(obs) == len(words), distinct)
