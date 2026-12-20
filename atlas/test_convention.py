"""Convention bit dynamics, two-input rule landscape, and mixed-convention failure."""
from collections import deque
from itertools import combinations, product
from unittest import TestCase

from atlas.test_turnover import (
    ALL_GRAPHS,
    EDGES,
    EDGE_INDEX,
    VERTS,
    edge_bit,
    edge_key,
    triangle_parities,
    triangle_parity,
    uniform_parity,
)

TABLES = tuple(product((0, 1), repeat=4))
CUBE_EDGES = ((0, 1), (0, 2), (1, 3), (2, 3))
MAX_TABLES = {(0, 1, 1, 0), (1, 0, 0, 1)}
PROJECTIONS = {(0, 0, 1, 1), (1, 1, 0, 0), (0, 1, 0, 1), (1, 0, 1, 0)}


def star_parity(graph, vertex):
    parity = 0
    for u in VERTS:
        if u != vertex:
            parity ^= edge_bit(graph, vertex, u)
    return parity


def recruit(graph, vertex, bits):
    """Replace vertex: each survivor sets its new link to XOR of its two remaining links and its bit."""
    if isinstance(bits, int):
        bits = (bits, bits, bits)
    survivors = tuple(u for u in VERTS if u != vertex)
    kept = {e: graph[EDGE_INDEX[e]] for e in combinations(survivors, 2)}
    for u, bit in zip(survivors, bits):
        a, b = (w for w in survivors if w != u)
        kept[edge_key(vertex, u)] = edge_bit(graph, u, a) ^ edge_bit(graph, u, b) ^ bit
    return tuple(kept[e] for e in EDGES)


def cube_edge_score(table):
    """Count edges of the 2-cube {0,1}^2 across which a two-input truth table changes output."""
    return sum(table[i] != table[j] for i, j in CUBE_EDGES)


def single_entry_neighbors(table):
    return tuple(table[:i] + (table[i] ^ 1,) + table[i + 1:] for i in range(4))


def min_steps_to_max(start, allow_neutral):
    """Shortest path length in single-entry flips to MAX_TABLES under strict or non-decreasing gain."""
    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        cur, dist = queue.popleft()
        if cur in MAX_TABLES:
            return dist
        cur_score = cube_edge_score(cur)
        for nxt in single_entry_neighbors(cur):
            nxt_score = cube_edge_score(nxt)
            ok = nxt_score >= cur_score if allow_neutral else nxt_score > cur_score
            if ok and nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, dist + 1))
    return None


class ConventionDynamicsTest(TestCase):
    def test_star_parity_and_next_event_freeze_or_flip(self):
        self.assertEqual(len(ALL_GRAPHS), 64)
        for g in ALL_GRAPHS:
            for v1 in VERTS:
                survivors = tuple(u for u in VERTS if u != v1)
                surv_parity = triangle_parity(g, *survivors)
                for s in (0, 1):
                    g1 = recruit(g, v1, s)
                    for a, b in combinations(survivors, 2):
                        self.assertEqual(edge_bit(g1, a, b), edge_bit(g, a, b))
                    self.assertEqual(uniform_parity(g1), surv_parity)
                    self.assertEqual(tuple(star_parity(g1, u) for u in VERTS), (s,) * 4)

                    for v2 in VERTS:
                        g_same = recruit(g1, v2, s)
                        self.assertEqual(g_same, g1)

                        g_opp = recruit(g1, v2, s ^ 1)
                        changed = {
                            e for e in EDGES if g_opp[EDGE_INDEX[e]] != g1[EDGE_INDEX[e]]
                        }
                        expected_new = {edge_key(v2, u) for u in VERTS if u != v2}
                        self.assertEqual(len(expected_new), 3)
                        self.assertEqual(changed, expected_new)
                        self.assertEqual(uniform_parity(g_opp), surv_parity)
                        self.assertEqual(
                            tuple(star_parity(g_opp, u) for u in VERTS), (s ^ 1,) * 4
                        )


class TruthTableLandscapeTest(TestCase):
    def test_cube_edge_scores_and_single_entry_ascent(self):
        self.assertEqual(len(TABLES), 16)
        scores = {t: cube_edge_score(t) for t in TABLES}
        max_score = max(scores.values())
        self.assertEqual(max_score, 4)

        max_scorers = {t for t, sc in scores.items() if sc == max_score}
        self.assertEqual(max_scorers, MAX_TABLES)

        strict_local_blocked = {
            t
            for t in TABLES
            if t not in max_scorers
            and all(scores[u] <= scores[t] for u in single_entry_neighbors(t))
        }
        self.assertEqual(strict_local_blocked, PROJECTIONS)

        strict_unreachable = {
            t for t in TABLES if min_steps_to_max(t, allow_neutral=False) is None
        }
        self.assertEqual(strict_unreachable, PROJECTIONS)

        neutral_dists = {t: min_steps_to_max(t, allow_neutral=True) for t in TABLES}
        for t, dist in neutral_dists.items():
            self.assertIsNotNone(dist)
            self.assertLessEqual(dist, 2)
        self.assertEqual(max(neutral_dists.values()), 2)


class MixedConventionTest(TestCase):
    def test_mixed_survivor_conventions_always_break_uniformity(self):
        for g in ALL_GRAPHS:
            for v in VERTS:
                survivors = tuple(u for u in VERTS if u != v)
                surv_parity = triangle_parity(g, *survivors)
                for bits in product((0, 1), repeat=3):
                    g1 = recruit(g, v, bits)
                    if len(set(bits)) == 1:
                        self.assertEqual(uniform_parity(g1), surv_parity)
                    else:
                        self.assertIsNone(uniform_parity(g1))
                        parities = triangle_parities(g1)
                        self.assertEqual(parities.count(0), 2)
                        self.assertEqual(parities.count(1), 2)

    def test_mixed_population_assignments_fail_uniformity(self):
        uniform_graphs = tuple(g for g in ALL_GRAPHS if uniform_parity(g) is not None)
        for conv in product((0, 1), repeat=len(VERTS)):
            preserves_all = all(
                uniform_parity(
                    recruit(g, v, tuple(conv[u] for u in VERTS if u != v))
                )
                == uniform_parity(g)
                for g in uniform_graphs
                for v in VERTS
            )
            self.assertEqual(preserves_all, len(set(conv)) == 1)
