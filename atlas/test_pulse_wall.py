"""Finite checks for the three-slot pulse wall and its shielding effect."""

from collections import Counter
from itertools import product
import unittest

from atlas.test_exchange_pulse import defects, step
from atlas.test_pulse_rigidity import encode, legal, next_state, reads, stars


WALLS = ((0, 1),) * 3
MIDDLE = ((1, 2), (2, 3), (3, 4))
RIGHT = ((4, 5),) * 3
EDGES = WALLS + MIDDLE + RIGHT
TAGS = "BSD" + "BDS" + "ASD"
EXTERIOR = ((0, 6), (1, 7), (4, 8), (5, 9))
TRACE_TAGS = (TAGS, "ADSASBSBD", "SDBSDADAS", "DSADDSDSB",
              "DBSDDDSDA", "SADSDDBDS")
TRACE_READS = ((True, False), (False, True), (False, False),
               (False, False), (False, False), (False, False))


def layer_pair(tags, bits):
    """Choose the two data bits for each tag, retaining the tag word."""
    old, new = [], []
    for tag, bit in zip(tags, bits):
        if tag == "A":
            old.append(None)
            new.append(bit)
        elif tag == "B":
            old.append(bit)
            new.append(None)
        elif tag == "S":
            old.append(bit)
            new.append(bit)
        else:
            old.append(bit)
            new.append(1 - bit)
    return tuple(old), tuple(new)


def current(observer, pair):
    old, new = (defects(EDGES, layer) for layer in pair)
    a, b = observer
    return int(a in old and b in new) - int(b in old and a in new)


class PulseWallTests(unittest.TestCase):
    def test_all_bit_assignments_have_the_wall_trace(self):
        inc = stars(EDGES)
        for bits in product((0, 1), repeat=len(EDGES)):
            pair = layer_pair(TAGS, bits)
            self.assertTrue(legal(inc, TAGS))
            for expected, expected_read in zip(TRACE_TAGS, TRACE_READS):
                self.assertEqual(encode(pair), expected)
                self.assertEqual(reads(inc, encode(pair))[2:4], expected_read)
                pair = step(EDGES, *pair)

    def test_exterior_edges_are_exhaustively_shielded(self):
        edges = EDGES + EXTERIOR
        inc = stars(edges)
        for outside in product("ABSD", repeat=len(EXTERIOR)):
            tags = TAGS + "".join(outside)
            if not legal(inc, tags):
                continue
            pair = layer_pair(tags, (0,) * len(edges))
            for expected, reading in zip(TRACE_TAGS * 2, TRACE_READS * 2):
                self.assertEqual(encode(pair)[:9], expected)
                self.assertEqual(reads(inc, encode(pair))[2:4], reading)
                pair = step(edges, *pair)

    def test_removing_the_walls_exposes_the_centre(self):
        edges = MIDDLE + EXTERIOR
        inc = stars(edges)
        for outside, fourth in (("SSSS", (True, False)), ("DDDD", (False, False))):
            tags = "BDS" + outside
            self.assertTrue(legal(inc, tags))
            pair = layer_pair(tags, (0,) * len(edges))
            for expected in TRACE_READS[:3] + (fourth,):
                self.assertEqual(reads(inc, encode(pair))[2:4], expected)
                pair = step(edges, *pair)

    def test_observer_reversal_mirrors_the_sign(self):
        for bits in product((0, 1), repeat=len(EDGES)):
            pair = layer_pair(TAGS, bits)
            for expected in (1, 0, 0, 0, 0, 0):
                pair = step(EDGES, *pair)
                self.assertEqual(current((2, 3), pair), expected)
                self.assertEqual(current((3, 2), pair), -expected)

    def test_census_separates_initial_states_from_orbits(self):
        inc = stars(EDGES)
        for right, by_start, by_orbit in (
                ("ASD", {(6, -1): 3, (6, 1): 3, (24, -3): 4, (24, 3): 4, (48, 0): 16},
                 {(6, -1): 3, (6, 1): 3, (24, -3): 1, (24, 3): 1, (48, 0): 2}),
                ("BSD", {(6, 0): 6, (42, 0): 14, (66, 0): 11},
                 {(6, 0): 6, (42, 0): 2, (66, 0): 1})):
            seen = {}
            for middle in map("".join, product("ABSD", repeat=3)):
                word = "BSD" + middle + right
                if not legal(inc, word):
                    continue
                orbit, state = [], word
                while state not in orbit:
                    orbit.append(state)
                    state = next_state(EDGES, inc, state)
                self.assertEqual(state, word)
                obs = [reads(inc, z)[2:4] for z in orbit]
                ticks = [a * d - b * c for (a, b), (c, d) in zip(obs, obs[1:] + obs[:1])]
                self.assertEqual(sum(map(abs, ticks)), abs(sum(ticks)))
                seen[word] = min(orbit), (len(orbit), sum(ticks))
            self.assertEqual(Counter(label for _, label in seen.values()), by_start)
            self.assertEqual(Counter(dict(seen.values()).values()), by_orbit)
