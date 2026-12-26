"""Integer path counts for a free ring and paired unmarked records."""
from collections import Counter
from itertools import product
import unittest

from test_circular_order import build_trace, min_rotation


def redraw(states, i, match):
    result = Counter()
    for (s, x), mass in states.items():
        for bit in (0, 1):
            reward = match if bit == s[i] ^ s[(i+1) % len(x)] else 1
            result[s, x[:i]+(bit,)+x[i+1:]] += reward*mass
    return result


class LoopRefresh(unittest.TestCase):
    def test_last_update(self):
        n, match = 4, 3
        words = list(product(range(2), repeat=n))
        states = Counter(product(words, words))
        seen = set()
        for i in (2, 1, 2, 0, 1, 3, 3):
            seen.add(i)
            states = redraw(states, i, match)
            visible = Counter()
            for (_, x), mass in states.items():
                visible[x] += mass
            total = sum(visible.values())
            for x, mass in visible.items():
                delta = (-1)**sum(x) if len(seen) == n else 0
                self.assertEqual(mass * 2**(2*n), total*(2**n + delta))
            for j in range(n):
                hist = Counter()
                for x, mass in visible.items():
                    hist[x[:j] + x[j+1:]] += mass
                self.assertEqual(set(hist.values()), {total//2**(n-1)})

    def test_relative_signal(self):
        for k in (2, 4, 6, 8):
            signs = {}
            rows = []
            for x in product(range(2), repeat=k):
                t = build_trace(x)
                s = (-1)**sum(x)
                a = 0 if all(x) else s
                for trace, value in ((t, a), (t[::-1], -a)):
                    self.assertEqual(signs.setdefault(min_rotation(trace), value), value)
                rows.append((s, signs[min_rotation(t)]))
            for bias in (0, 1, 17, 99):
                score = sum((100+bias*s*t)*a*b for (s,a), (t,b) in product(rows, repeat=2))
                self.assertEqual(score, 100+bias*(2**k-1)**2)


if __name__ == "__main__":
    unittest.main()
