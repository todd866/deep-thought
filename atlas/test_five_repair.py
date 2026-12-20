"""Five-survivor single-edge repair on K6 and four-survivor negative control."""
from itertools import combinations, product
from unittest import TestCase

VERTS = (0, 1, 2, 3, 4, 5)
EDGES = tuple(combinations(VERTS, 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
TRIANGLES = tuple(combinations(VERTS, 3))

FOUR_VERTS = (0, 1, 2, 3)
FOUR_EDGES = tuple(combinations(FOUR_VERTS, 2))


def edge_key(u, v):
    return (u, v) if u < v else (v, u)


def organised_graphs(verts, edges):
    """Map every distinct organised graph g(i, j) = c XOR x_i XOR x_j to its class c."""
    graphs = {}
    for c in (0, 1):
        for x in product((0, 1), repeat=len(verts)):
            g = tuple(c ^ x[i] ^ x[j] for i, j in edges)
            if g in graphs:
                assert graphs[g] == c
            graphs[g] = c
    return graphs


def triangle_parity(graph, a, b, c):
    return (
        graph[EDGE_INDEX[edge_key(a, b)]]
        ^ graph[EDGE_INDEX[edge_key(a, c)]]
        ^ graph[EDGE_INDEX[edge_key(b, c)]]
    )


def three_paths(a, b, others):
    """Three length-3 paths from a to b through cyclically adjacent pairs of others."""
    return tuple(
        (
            edge_key(a, others[k]),
            edge_key(others[k], others[(k + 1) % 3]),
            edge_key(others[(k + 1) % 3], b),
        )
        for k in range(3)
    )


def repair_and_rebuild(graph, removed, flipped_edge=None):
    """Restore surviving links by majority over 3 length-3 paths, then rebuild lost star."""
    survivors = tuple(u for u in VERTS if u != removed)
    surv_edges = tuple(combinations(survivors, 2))

    obs = {e: graph[EDGE_INDEX[e]] for e in surv_edges}
    if flipped_edge is not None:
        obs[flipped_edge] ^= 1

    repaired = {}
    for a, b in surv_edges:
        others = tuple(u for u in survivors if u not in (a, b))
        votes = [
            obs[e1] ^ obs[e2] ^ obs[e3]
            for e1, e2, e3 in three_paths(a, b, others)
        ]
        repaired[(a, b)] = 1 if sum(votes) >= 2 else 0

    rebuilt = dict(repaired)
    for u in survivors:
        parity = 0
        for w in survivors:
            if w != u:
                parity ^= repaired[edge_key(u, w)]
        rebuilt[edge_key(removed, u)] = parity

    return repaired, tuple(rebuilt[e] for e in EDGES)


class FiveRepairTest(TestCase):
    def test_three_paths_are_edge_disjoint_and_avoid_target(self):
        survivors = (0, 1, 2, 3, 4)
        surv_edges = set(combinations(survivors, 2))
        for a, b in surv_edges:
            others = tuple(u for u in survivors if u not in (a, b))
            paths = three_paths(a, b, others)
            used = [e for path in paths for e in path]
            self.assertEqual(len(used), 9)
            self.assertEqual(len(set(used)), 9)
            self.assertEqual(set(used), surv_edges - {(a, b)})

    def test_exhaustive_five_survivor_repair_and_rebuild(self):
        organised = organised_graphs(VERTS, EDGES)
        self.assertEqual(len(organised), 64)
        self.assertEqual(sum(c == 0 for c in organised.values()), 32)
        self.assertEqual(sum(c == 1 for c in organised.values()), 32)
        self.assertEqual(len(TRIANGLES), 20)

        checked = 0
        for g, c in organised.items():
            for removed in VERTS:
                survivors = tuple(u for u in VERTS if u != removed)
                surv_edges = tuple(combinations(survivors, 2))
                self.assertEqual(len(surv_edges), 10)
                for flipped in (None,) + surv_edges:
                    repaired, rebuilt = repair_and_rebuild(g, removed, flipped)
                    for e in surv_edges:
                        self.assertEqual(repaired[e], g[EDGE_INDEX[e]])
                        self.assertEqual(rebuilt[EDGE_INDEX[e]], g[EDGE_INDEX[e]])
                    parities = tuple(
                        triangle_parity(rebuilt, *tri) for tri in TRIANGLES
                    )
                    self.assertEqual(parities, (c,) * 20)
                    self.assertEqual(organised[rebuilt], c)
                    checked += 1

        self.assertEqual(checked, 64 * 6 * 11)

    def test_four_survivor_single_corruption_compatible_with_both_classes(self):
        organised_4 = organised_graphs(FOUR_VERTS, FOUR_EDGES)
        self.assertEqual(len(organised_4), 16)
        self.assertEqual(sum(c == 0 for c in organised_4.values()), 8)
        self.assertEqual(sum(c == 1 for c in organised_4.values()), 8)

        checked = 0
        for g, c in organised_4.items():
            for idx, (a, b) in enumerate(FOUR_EDGES):
                corrupted = g[:idx] + (g[idx] ^ 1,) + g[idx + 1 :]
                self.assertNotIn(corrupted, organised_4)

                matches = [
                    (h, hc)
                    for h, hc in organised_4.items()
                    if sum(x != y for x, y in zip(corrupted, h)) == 1
                ]
                self.assertEqual(len(matches), 2)
                self.assertEqual({hc for _, hc in matches}, {0, 1})

                opp = tuple(u for u in FOUR_VERTS if u not in (a, b))
                opp_idx = FOUR_EDGES.index(opp)
                partner = (
                    corrupted[:opp_idx]
                    + (corrupted[opp_idx] ^ 1,)
                    + corrupted[opp_idx + 1 :]
                )
                self.assertEqual(organised_4[partner], c ^ 1)
                checked += 1

        self.assertEqual(checked, 16 * 6)
