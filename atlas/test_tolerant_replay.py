"""Finite error checks for autonomous prefix replay."""
from collections import Counter
from itertools import product
import unittest

if __package__:
    from .test_dyadic_replay import triples
else:
    from test_dyadic_replay import triples


def best_cycle(word, start, period):
    # Transient outputs can be exact. Each cycle position emits its mode.
    counts = [Counter(word[i::period]) for i in range(start, start+period)]
    return sum(sum(c.values()) - max(c.values(), default=0) for c in counts)


class TestApproximation(unittest.TestCase):
    def test_all_small_updates(self):
        # Enumerate all maps, starting at state zero by relabelling.
        for n in range(1, 15):
            word = list(triples(n))
            for m in range(1, 5):
                best = n
                for update in product(range(m), repeat=m):
                    counts = [Counter() for _ in range(m)]
                    state = 0
                    for value in word:
                        counts[state][value] += 1
                        state = update[state]
                    best = min(best, n-sum(max(c.values(), default=0) for c in counts))
                self.assertEqual(best, min(best_cycle(word, s, m-s) for s in range(m)))

    def test_dyadic_endpoints(self):
        for k in range(8):
            a = 2**k
            word = list(triples(4*a+1))
            for m in range(1, min(2*a+3, 32)):
                e = min(best_cycle(word, s, m-s) for s in range(m))
                self.assertGreaterEqual(e, min(a, 2*a+1-m))
                self.assertGreaterEqual(3*e+2*m, 4*a)


class TestFourStates(unittest.TestCase):
    def test_fixed_four_cycle(self):
        # Hardwire x = 1 and follow y and the clock exactly.
        cycle = ((1, 1, 0), (1, 1, 1), (1, 0, 1), (1, 0, 0))
        for k in range(1, 15):
            p = 2**k
            misses = sum(value != cycle[t % 4] for t, value in enumerate(triples(p+1)))
            if k % 2:
                self.assertEqual(3 * misses, p + 4)
            else:
                self.assertEqual(3 * misses, 2*p + 4)


if __name__ == "__main__":
    unittest.main()
