"""Cross-block information in a continuous sign history."""
from collections import defaultdict
from fractions import Fraction
import unittest
from itertools import product


def encode(message, tape, state):
    x, y = state
    for m, b in zip(message, tape):
        yield x, x ^ y, y ^ b
        x, y = x ^ m, y ^ b


class StreamTest(unittest.TestCase):
    def test_all_messages_share_one_parity_stream(self):
        for n in range(1, 6):
            for tape in product(range(2), repeat=n):
                for state in product(range(2), repeat=2):
                    traces = set()
                    for message in product(range(2), repeat=n):
                        trace = tuple(encode(message, tape, state))
                        self.assertEqual(tuple(x ^ y ^ z for x, y, z in trace), tape)
                        self.assertEqual(tuple(a[0] ^ b[0] for a, b in
                                               zip(trace, trace[1:])), message[:-1])
                        traces.add(trace)
                    self.assertEqual(len(traces), 2 ** (n - 1))


SIGNS = (-1, 1)
READS = (
    ("AB",),        # t0
    ("BC",),        # t1
    ("CA", "AB"),   # t2
    ("BC",),        # t3
    ("CA",),        # t4
)


def read_pair(state, pair):
    a, b, c = state
    if pair == "AB":
        return a * b
    if pair == "BC":
        return b * c
    return c * a


def step_dist(dist, a, b, c):
    a, b, c = Fraction(a), Fraction(b), Fraction(c)
    trans = [
        (da, db, dc, ((1 + da * a) / 2) * ((1 + db * b) / 2) * ((1 + dc * c) / 2))
        for da in SIGNS
        for db in SIGNS
        for dc in SIGNS
    ]
    nxt = defaultdict(Fraction)
    for (obs, (sa, sb, sc)), prob in dist.items():
        for da, db, dc, w in trans:
            if w:
                nxt[(obs, (sa * da, sb * db, sc * dc))] += prob * w
    return nxt


def exact_reading_dist(a, b, c):
    dist = {
        ((), (sa, sb, sc)): Fraction(1, 8)
        for sa in SIGNS
        for sb in SIGNS
        for sc in SIGNS
    }
    for t, pairs in enumerate(READS):
        if t > 0:
            dist = step_dist(dist, a, b, c)
        nxt = defaultdict(Fraction)
        for (obs, state), prob in dist.items():
            ext = tuple(read_pair(state, p) for p in pairs)
            nxt[(obs + ext, state)] += prob
        dist = nxt
    out = defaultdict(Fraction)
    for (obs, _state), prob in dist.items():
        out[obs] += prob
    return dict(out)


def parity_pair_dist(obs_dist):
    out = defaultdict(Fraction)
    for (r0, r1, r2, r3, r4, r5), prob in obs_dist.items():
        out[(r0 * r1 * r2, r3 * r4 * r5)] += prob
    return dict(out)


def optimal_success(p, q):
    keys = p.keys() | q.keys()
    return sum((max(p.get(k, Fraction(0)), q.get(k, Fraction(0))) for k in keys), Fraction(0)) / 2


class TestSixReadingClassification(unittest.TestCase):
    def test_parity_product_law_and_strict_gain(self):
        half = Fraction(1, 2)
        zero = Fraction(0)
        live = exact_reading_dist(half, half, half)
        null = exact_reading_dist(zero, half, half)

        self.assertEqual(len(live), 64)
        self.assertEqual(len(null), 64)
        self.assertEqual(sum(live.values(), Fraction(0)), 1)
        self.assertEqual(sum(null.values(), Fraction(0)), 1)

        for (a, b, c), dist in (((half, half, half), live), ((zero, half, half), null)):
            mean = a * a * b * c
            pdist = parity_pair_dist(dist)
            m1 = {s: sum((v for (p1, _), v in pdist.items() if p1 == s), Fraction(0)) for s in SIGNS}
            m2 = {s: sum((v for (_, p2), v in pdist.items() if p2 == s), Fraction(0)) for s in SIGNS}
            for s1 in SIGNS:
                for s2 in SIGNS:
                    expected = ((1 + s1 * mean) / 2) * ((1 + s2 * mean) / 2)
                    self.assertEqual(pdist[(s1, s2)], m1[s1] * m2[s2])
                    self.assertEqual(pdist[(s1, s2)], expected)

        parity_acc = optimal_success(parity_pair_dist(live), parity_pair_dist(null))
        full_acc = optimal_success(live, null)

        self.assertEqual(parity_acc, Fraction(1057, 2048))
        self.assertEqual(full_acc, Fraction(1069, 2048))
        self.assertGreater(full_acc, parity_acc)
        self.assertEqual(full_acc - parity_acc, Fraction(3, 512))


if __name__ == "__main__":
    unittest.main()
