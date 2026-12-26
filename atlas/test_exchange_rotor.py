"""Directed edge currents in the existing two-layer exchange dynamics."""
from collections import Counter
from itertools import combinations, product
import unittest
from atlas.test_exchange_pulse import PATH, TRIANGLE, RING, defects, histories, step

P3 = RING[:3]
LEAD = (0, None, 1, 1, None, 0)
FOLLOW = (0, 0, None, 1, 1, None)
LINK = (0, 1, 1, 0, 1, 1)


def current(edge, x, y):
    a, b = edge
    return int(a in x and b in y) - int(b in x and a in y)


def traces(edges, before, seed=0):
    def layer(t):
        for i, (a, b) in enumerate(edges):
            phase = LEAD if a in before and b in before else (
                FOLLOW if a not in before and b not in before else LINK)
            z = phase[t]
            yield None if z is None else z ^ ((seed >> i) & 1)
    return [tuple(layer(t)) for t in range(6)]


def colouring(edges, first):
    # Begin with one edge. Any remaining vertex with neighbours solely
    # inside that edge must join it. No other edge outside is lost.
    active = {a for e in edges for a in e}
    rest = {a for e in edges if set(e).isdisjoint(first) for a in e}
    return active - rest


def census(edges, observers):
    pairs = histories(edges, 1)
    runs = Counter()
    while pairs:
        start = pair = next(iter(pairs))
        ticks = period = 0
        while pair in pairs:
            pairs.remove(pair)
            x, y = pair
            ticks += current(observers, defects(edges, x), defects(edges, y))
            period += 1
            pair = step(edges, x, y)
        assert pair == start
        runs[period, ticks] += period
    return runs


class ExchangeRotorTest(unittest.TestCase):
    def test_paired_path_all_seeds(self):
        lanes = set()
        for seed in range(8):
            z = traces(P3, {0, 1}, seed)
            for i in range(6):
                x, y = z[i], z[(i+1) % 6]
                self.assertEqual(step(P3, x, y), (y, z[(i+2) % 6]))
                self.assertEqual(current((1, 2), defects(P3, x), defects(P3, y)),
                                 int(i % 3 == 1))
                lanes.add((x, y))
        self.assertEqual(len(lanes), 24)  # shifting by three changes two seed bits
        self.assertTrue(lanes.isdisjoint({(y, x) for x, y in lanes}))

    def test_exhaustive_pair_census(self):
        counts = census(P3, (1, 2))
        self.assertEqual(sum(counts.values()), 400)
        self.assertEqual({k: v for k, v in counts.items() if k[1]},
                         {(6, 2): 24, (6, -2): 24})
        for edges in (PATH, TRIANGLE, ((0, 1), (0, 2), (0, 3))):
            for x, y in histories(edges, 1):
                self.assertFalse(defects(edges, x) and defects(edges, y))

    def test_every_graph_on_five_vertices(self):
        possible = tuple(combinations(range(5), 2))
        seen = 0
        for mask in range(1 << len(possible)):
            edges = tuple(e for i, e in enumerate(possible) if mask >> i & 1)
            witness = next(((e, f) for e, f in combinations(edges, 2)
                            if set(e).isdisjoint(f)), None)
            if witness is None:
                continue
            seen += 1
            e, f = witness
            lead = colouring(edges, e)
            self.assertTrue(set(e) <= lead)
            self.assertTrue(set(f).isdisjoint(lead))
            active = {v for edge in edges for v in edge}
            z = traces(edges, lead, mask)
            for i in range(6):
                x, y = z[i], z[(i+1) % 6]
                self.assertEqual(step(edges, x, y), (y, z[(i+2) % 6]))
                self.assertEqual(defects(edges, x), (set(), lead, active-lead)[i % 3])
                self.assertEqual(current((e[0], f[0]), defects(edges, x), defects(edges, y)),
                                 int(i % 3 == 1))
        self.assertEqual(seen, 1024 - (1 + 10 + 5*(6+4+1) + 10))

    def test_all_local_traces_and_rate(self):
        states = (set(), {0}, {1}, {0, 1})
        def potential(x):
            return int(0 in x) - int(1 in x)
        for x, y in product(states, repeat=2):
            if x.isdisjoint(y):
                self.assertLessEqual(3*current((0, 1), x, y),
                                     1 + potential(x) - potential(y))
        for word in product(states, repeat=6):
            pairs = list(zip(word, word[1:]+word[:1]))
            if all(x.isdisjoint(y) for x, y in pairs):
                ticks = sum(current((0, 1), x, y) for x, y in pairs)
                if ticks == 2:
                    self.assertIn(word, [(states[i], states[(i+1)%3], states[(i+2)%3])*2
                                         for i in range(3)])

    def test_compose_with_reversible_program(self):
        # A five-cycle programme independent of the hidden six-cycle.
        for pair in histories(P3, 1):
            x, y = pair
            d = current((1, 2), defects(P3, x), defects(P3, y))
            for state in range(5):
                new = ((state + d) % 5, step(P3, x, y))
                u, v = new[1]
                _, old = step(P3, v, u)
                recovered = (new[0] + current((1, 2), defects(P3, u), defects(P3, old))) % 5
                self.assertEqual((recovered, old, u), (state, x, y))
