"""Exhaust legal transitions. Tuples are newest first."""
from itertools import product
import unittest


def queues(p, d):
    return [q for n in range(d+1) for q in product(range(p), repeat=n)]


def extend(states, pairs):
    partial = dict(pairs)
    assert len(partial) == len(pairs) == len(set(partial.values()))
    partial.update(zip(sorted(states - partial.keys()), sorted(states - set(partial.values()))))
    assert set(partial) == set(partial.values()) == states
    return partial


class ReplyQueue(unittest.TestCase):
    def test_every_legal_edge(self):
        for p, d in product(range(2, 5), range(1, 6)):
            qs = queues(p, d)
            states = set(qs[1:])
            self.assertEqual(len(states), sum(p**i for i in range(1, d+1)))
            enc = {q: q or (0,)*d for q in qs}
            short = [q for q in qs if len(q) < d]
            for a in range(p):
                w = extend(states, [(enc[q], enc[(a,)+q]) for q in short])
                f = extend(states, [(enc[q+(a,)], enc[q]) for q in short])
                for q in short:
                    self.assertEqual(w[enc[q]][0], a)
                    self.assertEqual(w[enc[q]], enc[(a,)+q])
                    self.assertEqual(f[enc[q+(a,)]], enc[q])

    def test_binary_depth_two_lower(self):
        # Try each possible identification of two different nonempty
        # words. Closing under inverse commands must force a display clash.
        qs = queues(2, 2)
        for i, q in enumerate(qs[1:], 1):
            for r in qs[i+1:]:
                a, b = q, r
                while a and b and a[0] == b[0]:
                    a, b = a[1:], b[1:]
                if not a or not b:
                    marker = 1-(a or b)[0]
                    a, b = a+(marker,), b+(marker,)
                    self.assertLessEqual(max(len(a), len(b)), 2)
                self.assertNotEqual(a[0], b[0])

    def test_newest_first_control(self):
        # Undoing the last push needs only the echoed value.
        for p, d in product(range(2, 5), range(1, 5)):
            states = set(product(range(p), repeat=d))
            for a in range(p):
                w = {s: ((s[-1]+a) % p,)+s[:-1] for s in states}
                inv = {v: u for u, v in w.items()}
                self.assertEqual(set(inv), states)
                for q in queues(p, d-1):
                    old = q+(0,)*(d-len(q))
                    self.assertEqual(w[old][0], a)
                    self.assertEqual(inv[w[old]], old)


if __name__ == '__main__':
    unittest.main()
