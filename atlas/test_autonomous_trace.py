import itertools
import math
import unittest


def step(state, m, c, L):
    i, x, y = state
    return ((i + 1) % L, x ^ m[i % len(m)], y ^ c[i % len(c)])


def inv_step(state, m, c, L):
    i, x, y = state
    j = (i - 1) % L
    return (j, x ^ m[j % len(m)], y ^ c[j % len(c)])


def min_period(seq):
    n = len(seq)
    return next(p for p in range(1, n + 1) if seq[p:] + seq[:p] == seq)


class TestReversibleAutonomousClock(unittest.TestCase):
    def test_exhaustive_words_1_to_5(self):
        words = [
            w for n in range(1, 6) for w in itertools.product((0, 1), repeat=n)
        ]
        primitive = {w: min_period(w) == len(w) for w in words}

        for m in words:
            lm = len(m)
            for c in words:
                lc = len(c)
                L = math.lcm(lm, lc)
                states = [
                    (i, x, y)
                    for i in range(L)
                    for x in (0, 1)
                    for y in (0, 1)
                ]
                nxt = {}
                for s in states:
                    i, x, y = s
                    ns = step(s, m, c, L)
                    nxt[s] = ns
                    self.assertEqual(inv_step(ns, m, c, L), s)
                    self.assertEqual(step(inv_step(s, m, c, L), m, c, L), s)
                    triple = (x, x ^ y, ns[2])
                    self.assertEqual(
                        triple[0] ^ triple[1] ^ triple[2], c[i % lc]
                    )
                    self.assertEqual(x ^ ns[1], m[i % lm])
                self.assertEqual(set(nxt.values()), set(states))

                mx = sum(m[j % lm] for j in range(L)) & 1
                cx = sum(c[j % lc] for j in range(L)) & 1
                expected = 2 * L if (mx | cx) else L
                both_prim = primitive[m] and primitive[c]

                seen = set()
                for s0 in states:
                    if s0 in seen:
                        continue
                    cur = s0
                    stream = []
                    while cur not in seen:
                        seen.add(cur)
                        ns = nxt[cur]
                        stream.append((cur[1], cur[1] ^ cur[2], ns[2]))
                        cur = ns
                    self.assertEqual(cur, s0)
                    self.assertEqual(len(stream), expected)
                    if both_prim:
                        self.assertEqual(min_period(stream), expected)


if __name__ == "__main__":
    unittest.main()
