"""Independent, edge-indexed checks of the cached rule."""
from itertools import combinations, permutations
from unittest import TestCase

from atlas.test_turnover import (
    ALL_GRAPHS, EDGES, VERTS, edge_bit, triangle_parities, uniform_parity,
)


def recruit(g, v):
    bits = {e: x for e, x in zip(EDGES, g) if v not in e}
    for j in VERTS:
        if j == v:
            continue
        memory = sum(edge_bit(g, j, i) for i in VERTS if i != j) % 2
        surviving = sum(x for e, x in bits.items() if j in e and v not in e)
        bits[tuple(sorted((j, v)))] = (1 + memory + surviving) % 2
    return tuple(bits[e] for e in EDGES)


def run(g, order):
    for v in order:
        g = recruit(g, v)
    return g


class CachedTurnoverTest(TestCase):
    def test_reversible_motion_also_preserves_disorder(self):
        for g in ALL_GRAPHS:
            for v in VERTS:
                h = recruit(g, v)
                self.assertEqual(sum(x != y for x, y in zip(g, h)), 3)
                self.assertEqual(triangle_parities(h), triangle_parities(g))
                self.assertEqual(recruit(h, v), g)
            for order in permutations(VERTS):
                self.assertEqual(run(g, order), g)

    def test_reach_every_configuration_in_class(self):
        for g in ALL_GRAPHS:
            c = uniform_parity(g)
            if c is not None:
                states = {run(g, w) for n in range(4) for w in combinations((1, 2, 3), n)}
                self.assertEqual(states, {h for h in ALL_GRAPHS if uniform_parity(h) == c})
