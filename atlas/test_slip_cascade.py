"""Compare observed partitions with the exact direction count."""
import unittest
from collections import Counter
from itertools import product


def obs(x):
    return tuple(min(p, 14-p) for p in x)


def step(x, t, seed, sign=1):
    y = list(x)
    for j in range(t % 2, len(x), 2):
        live = (seed and t == 0) if j == 0 else obs(x[j-1:j])[0] not in (2, 5)
        y[j] = (x[j]+sign*(1 if live else 7)) % 14
    return tuple(y)


class Cascade(unittest.TestCase):
    def test_neutral_fibres(self):
        for n in range(1, 7):
            for seed in (False, True):
                partitions = [Counter() for _ in range(n+3)]
                for x in product((2, 5, 9, 12), repeat=n):
                    state = x
                    history = (obs(x),)
                    for t, counts in enumerate(partitions):
                        counts[history] += 1
                        nxt = step(state, t, seed)
                        self.assertEqual(step(nxt, t, seed, -1), state)
                        history += (obs(nxt),)
                        state = nxt
                for t, counts in enumerate(partitions):
                    expected = 2**(max(0, n-t) if seed else n)
                    self.assertEqual(set(counts.values()), {expected})

    def test_all_phases(self):
        for seed in (False, True):
            frames = {}
            for x in product(range(14), repeat=4):
                state = x
                history = (obs(x),)
                for t in range(4):
                    nxt = step(state, t, seed)
                    self.assertEqual(step(nxt, t, seed, -1), state)
                    history += (obs(nxt),)
                    state = nxt
                self.assertEqual(frames.setdefault(history[::2], history), history)
