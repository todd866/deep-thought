"""A finite ring agrees on short windows, then repeats exactly."""
from collections import Counter
from itertools import product
from unittest import TestCase


class StationaryTape(TestCase):
    def test_cyclic_control(self):
        for n in range(1,10):
            states = list(product((0,1), repeat=n))
            self.assertEqual(Counter(states),Counter(x[1:]+x[:1] for x in states))
            for k in range(n+1):
                law = Counter(x[:k] for x in states)
                self.assertEqual(len(law),2**k)
                self.assertEqual(set(law.values()),{2**(n-k)})
            long_words = {x+(x[0],) for x in states}
            self.assertEqual(len(long_words),2**n)
            self.assertTrue(all(w[0]==w[-1] for w in long_words))

    def test_past_and_frontier(self):
        for n in range(1,9):
            for x in product((0,1),repeat=n):
                for k in range(n+1):
                    now = x[k:]+x[:k]
                    self.assertEqual(tuple(now[i-k] for i in range(k)),x[:k])
                    if k < n:
                        self.assertEqual(now[0],x[k])
