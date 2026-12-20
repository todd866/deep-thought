"""Verify finite-state feedback observers on binary clocks t % 2^d."""
from itertools import product
import unittest


def step(delta, mod, comb):
    return delta[comb[0]][comb[1]], (comb[1] + 1) % mod


def trace(delta, d, s0, ticks, out_fn=lambda s, c: (c, s)):
    mod, comb, combs, outs = 1 << d, (s0, 0), [], []
    for _ in range(ticks):
        combs.append(comb)
        outs.append(out_fn(*comb))
        comb = step(delta, mod, comb)
    return combs, outs


def block_repeat(delta, d, s0):
    q, mod, seen, comb = len(delta), 1 << d, {}, (s0, 0)
    for k in range(q + 1):
        assert comb[1] == 0
        if comb[0] in seen:
            return seen[comb[0]], k - seen[comb[0]]
        seen[comb[0]] = k
        for _ in range(mod):
            comb = step(delta, mod, comb)
    raise AssertionError("no block repeat within q blocks")


class MemoryClockTest(unittest.TestCase):
    def check_observer(self, delta, d, s0, out_fn=lambda s, c: (c, s)):
        q, mod = len(delta), 1 << d
        a, b = block_repeat(delta, d, s0)
        self.assertTrue(0 <= a and 1 <= b and a + b <= q)
        start, period = a * mod, b * mod
        combs, outs = trace(delta, d, s0, start + 2 * period + 1, out_fn)
        self.assertEqual(combs[start], combs[start + period])
        for t in range(start, start + period + 1):
            self.assertEqual(combs[t][1], t % mod)
            self.assertEqual(combs[t + period], combs[t])
            self.assertEqual(outs[t + period], outs[t])
        return a, b, outs

    def test_exhaustive_d1_and_higher_d_observers(self):
        for q in (1, 2, 3):
            max_ab = 0
            for flat in product(range(q), repeat=2 * q):
                delta = [flat[2 * s:2 * s + 2] for s in range(q)]
                for s0 in range(q):
                    a, b, _ = self.check_observer(delta, 1, s0)
                    max_ab = max(max_ab, a + b)
            self.assertEqual(max_ab, q)
        for d, q in ((2, 3), (2, 4), (3, 5)):
            delta = [[(2 * s + c + 1) % q for c in range(1 << d)] for s in range(q)]
            self.check_observer(delta, d, 0, lambda s, c, q=q: (s + 3 * c) % (q + 1))

    def test_sharp_mod_q_counter(self):
        for d in (0, 1, 2, 3):
            mod = 1 << d
            for q in (1, 3, 5, 7):
                delta = [[(s + 1) % q] * mod for s in range(q)]
                a, b, outs = self.check_observer(delta, d, 0)
                period = mod * q
                self.assertEqual((a, b), (0, q))
                self.assertEqual(outs[:2 * period], [(t % mod, t % q) for t in range(2 * period)])
                for p in range(1, period):
                    self.assertTrue(all(outs[t] != outs[t + p] for t in range(period)))
