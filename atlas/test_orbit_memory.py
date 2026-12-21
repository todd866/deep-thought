"""Autonomous slowly-growing orbit registration and finite-colouring alias tests."""
from math import floor, lcm, log2
from random import Random
import unittest


def coord(t, k, i):
    return ((1 + i % 2) * t + k) % (2 * i + 3)


def log_label(t):
    return (t + 1).bit_length() - 1


def loglog_label(t):
    return (log_label(t) + 1).bit_length() - 1


def decode_step(oracle, label, label_fn, horizon_fn):
    """Recover (t, k) and next label from coordinate oracle and label alone."""
    horizon = horizon_fn(label)
    a, b = oracle(2 * horizon), oracle(2 * horizon + 1)
    t_hat, k_hat = b - a, 2 * a - b
    return t_hat, k_hat, label_fn(t_hat + 1)


class OrbitMemoryTest(unittest.TestCase):
    def test_autonomous_registration(self):
        for t in (0, 1, 2, 6, 7, 14, 15, 126, 127, 32766, 32767):
            self.assertEqual(log_label(t), floor(log2(t + 1)))
            self.assertEqual(loglog_label(t), floor(log2(log2(t + 1) + 1)))
        rng = Random(701)
        plays = [
            (0,) * 200, (1,) * 200, (0, 1) * 100,
            (0,) * 45 + (1,) * 20 + (0,) * 75 + (1,) * 60,
            tuple(rng.randrange(2) for _ in range(300)),
        ]
        long_play = tuple(rng.randrange(2) for _ in range(32800))
        schemes = (
            (log_label, lambda l: (1 << (l + 1)) - 1, plays),
            (loglog_label, lambda l: (1 << ((1 << (l + 1)) - 1)) - 1, plays + [long_play]),
        )
        for label_fn, horizon_fn, batch in schemes:
            for play in batch:
                t = k = prev_k = 0
                label, labels, bits = label_fn(0), set(), []
                for bit in (None,) + play:
                    if bit is not None:
                        t, k = t + 1, k + bit
                    queried = []
                    oracle = lambda i, _t=t, _k=k, _q=queried: (_q.append(i), coord(_t, _k, i))[1]
                    self.assertEqual(label, label_fn(t))
                    labels.add(label)
                    horizon = horizon_fn(label)
                    t_hat, k_hat, label = decode_step(oracle, label, label_fn, horizon_fn)
                    self.assertEqual((t_hat, k_hat), (t, k))
                    self.assertEqual(queried, [2 * horizon, 2 * horizon + 1])
                    if bit is not None:
                        bits.append(k_hat - prev_k)
                    prev_k = k_hat
                self.assertEqual(tuple(bits), play)
                self.assertEqual(max(labels), label_fn(len(play)))

    def test_finite_colouring_alias_attack(self):
        adversarial = lambda m: (lambda seen: lambda t: seen.setdefault(t, len(seen) % m))({})
        cases = (
            (3, 0, lambda t: t % 3, lambda j, t, c: (0, 1, j + 2)),
            (5, 2, lambda t: (t.bit_count() * 7 + t.bit_length()) % 5, lambda j, t, c: (c, 2 * c + 1, c + 4)),
            (6, 0, adversarial(6), lambda j, t, c: (j, j + 3, 2 * j + 1)),
            (4, 1, adversarial(4), lambda j, t, c: (2 * t, 2 * t + 1)),
        )
        for m, t0, colour, window_of in cases:
            ages, labels, windows, t, step = [], [], [], t0, 1
            for j in range(m + 1):
                c, w = colour(t), tuple(window_of(j, t, colour(t)))
                self.assertIn(c, range(m))
                ages.append(t); labels.append(c); windows.append(w)
                if j < m:
                    step = lcm(step, *(2 * i + 3 for i in w))
                    t += step
            for r in range(m + 1):
                for s in range(r + 1, m + 1):
                    self.assertLess(ages[r], ages[s])
                    self.assertEqual(tuple(coord(ages[s], 0, i) for i in windows[r]),
                                     tuple(coord(ages[r], 0, i) for i in windows[r]))
            aliases = [(r, s) for r in range(m + 1) for s in range(r + 1, m + 1) if labels[r] == labels[s]]
            self.assertTrue(aliases)
            r, s = aliases[0]
            self.assertNotEqual(coord(ages[r], 0, 2 * ages[s]), coord(ages[s], 0, 2 * ages[s]))

    def test_fixed_pair_price(self):
        for j in range(6):
            p = 4*j + 3
            ages = {}
            for t in range(6*p + 1):
                for k in range(t + 1):
                    pair = coord(t, k, 2*j), coord(t, k, 6*j + 3)
                    ages.setdefault(pair, set()).add(t)
                    self.assertEqual(p * (t // p) + (pair[1]-pair[0]) % p, t)
                self.assertEqual(max(map(len, ages.values())), t // p + 1)
