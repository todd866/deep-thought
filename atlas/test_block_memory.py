"""Verify exact block-counter memory cost on an arbitrary clock t % D."""
from math import gcd
import unittest


def ceil_div(n, d):
    return (n + d - 1) // d


def target(T, P, t):
    return t if t < T else T + (t - T) % P


def future_window(T, P, D, block):
    return tuple(target(T, P, block * D + i) for i in range(T + P))


def block_counter(T, P, D, blocks):
    a, states = ceil_div(T, D), ceil_div(T, D) + P // gcd(P, D)
    delta = [[s if c + 1 < D else (a if s + 1 == states else s + 1)
              for c in range(D)] for s in range(states)]
    out = [[target(T, P, s * D + c) for c in range(D)] for s in range(states)]
    s, used, boundaries, trace = 0, set(), [], []
    for t in range(blocks * D):
        c = t % D
        if c == 0:
            boundaries.append(s)
        used.add(s)
        trace.append(out[s][c])
        s = delta[s][c]
    return states, used, boundaries, trace


class BlockMemoryTest(unittest.TestCase):
    def check_case(self, T, P, D):
        a, b = ceil_div(T, D), P // gcd(P, D)
        expected = a + b
        if T:
            self.assertNotEqual(target(T, P, T - 1), target(T, P, T - 1 + P))
        self.assertTrue(all(target(T, P, T) != target(T, P, T + p) for p in range(1, P)))
        windows = [future_window(T, P, D, k) for k in range(a + 2 * b + 1)]
        self.assertEqual(len(set(windows[:expected])), expected)
        self.assertEqual(len(set(windows)), expected)
        for k in range(a, a + b + 1):
            self.assertEqual(windows[k + b], windows[k])
        blocks = a + 3 * b
        states, used, boundaries, trace = block_counter(T, P, D, blocks)
        self.assertEqual(states, expected)
        self.assertEqual(used, set(range(expected)))
        self.assertEqual(boundaries, [k if k < a else a + (k - a) % b for k in range(blocks)])
        self.assertEqual(trace, [target(T, P, t) for t in range(blocks * D)])
        return expected

    def test_exhaustive_small_grid(self):
        for T in range(8):
            for D in range(1, 9):
                for P in range(1, 9):
                    self.check_case(T, P, D)

    def test_specific_periods_and_clocks(self):
        self.assertEqual(self.check_case(0, 12, 8), 3)
        self.assertEqual(self.check_case(0, 8, 4), 2)


if __name__ == "__main__":
    unittest.main()
