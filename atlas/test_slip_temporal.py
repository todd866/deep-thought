"""Temporal selector checks over the Selector.lean one-pair table."""
from collections import Counter
from itertools import product
from unittest import TestCase

ROW, COL = (0, 1, 1, 2, 3, 3, 4, 4), (4, 1, 3, 0, 2, 4, 1, 2)
BASE = ((0, 6, 6, 7, 0), (0, 1, 1, 2, 0), (3, 1, 1, 2, 2), (3, 3, 4, 4, 5), (5, 6, 4, 7, 5))
PROBE, WEST, EAST = (4, 2), (0, 2), (4, 3)
CELLS = tuple(product(range(5), repeat=2))
SWAPS = ({}, {PROBE: EAST, EAST: PROBE}, {PROBE: WEST, WEST: EAST, EAST: PROBE})
LAWS = {
    'identity': lambda s, tag: s,
    'reset': lambda s, tag: 0,
    'feedback': lambda s, tag: (s + tag) % 3,
}


def step(law, s, cell):
    u = SWAPS[s].get(cell, cell)
    tag = BASE[u[0]][u[1]]
    return law(s, tag), u, tag


def run(law, s, tape):
    out = []
    for cell in tape:
        s, _, tag = step(law, s, cell)
        out.append(tag)
    return tuple(out), s


class SlipTemporalTest(TestCase):
    def test_uniform_word_histograms_match_across_laws_and_starts(self):
        for s, (x, y) in product(range(3), CELLS):
            _, _, tag = step(LAWS['identity'], s, (x, y))
            self.assertLess((x - ROW[tag]) % 5, 2)
            self.assertLess((y - COL[tag]) % 5, 2)
        singles = Counter(BASE[x][y] for x, y in CELLS)
        expected = {w: singles[w[0]] * singles[w[1]] * singles[w[2]]
                    for w in product(range(8), repeat=3)}
        tapes = list(product(CELLS, repeat=3))
        self.assertEqual(len(tapes), 25**3)
        for name, law in LAWS.items():
            for s0 in range(3):
                hist = Counter(run(law, s0, t)[0] for t in tapes)
                self.assertEqual(hist, expected, (name, s0))

    def test_full_state_transformed_cell_transitions(self):
        domain = list(product(range(3), CELLS))
        for name in ('identity', 'feedback'):
            counts = Counter(step(LAWS[name], s, c)[:2] for s, c in domain)
            self.assertEqual(set(counts), set(domain))
            self.assertEqual(set(counts.values()), {1})
        reset = Counter(step(LAWS['reset'], s, c)[:2] for s, c in domain)
        self.assertEqual(set(reset), {(0, u) for u in CELLS})
        self.assertEqual(set(reset.values()), {3})

    def test_two_probes_distinguish_identity_vs_reset_initial_one(self):
        self.assertEqual(run(LAWS['identity'], 1, (PROBE,))[0], (7,))
        self.assertEqual(run(LAWS['reset'], 1, (PROBE,))[0], (7,))
        self.assertEqual(run(LAWS['identity'], 1, (PROBE, PROBE)), ((7, 7), 1))
        self.assertEqual(run(LAWS['reset'], 1, (PROBE, PROBE)), ((7, 4), 0))
        self.assertEqual(run(LAWS['feedback'], 1, (PROBE, PROBE)), ((7, 6), 2))
