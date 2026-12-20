"""Signed K4 vertex turnover preserves uniform triangle parity."""
from itertools import combinations, permutations, product
from unittest import TestCase

VERTS = (0, 1, 2, 3)
EDGES = tuple(combinations(VERTS, 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
TRIANGLES = tuple(combinations(VERTS, 3))
ALL_GRAPHS = tuple(product((0, 1), repeat=len(EDGES)))


def edge_key(u, v):
    return (u, v) if u < v else (v, u)


def edge_bit(graph, u, v):
    return graph[EDGE_INDEX[edge_key(u, v)]]


def triangle_parity(graph, a, b, c):
    return edge_bit(graph, a, b) ^ edge_bit(graph, a, c) ^ edge_bit(graph, b, c)


def triangle_parities(graph):
    return tuple(triangle_parity(graph, *tri) for tri in TRIANGLES)


def uniform_parity(graph):
    parities = triangle_parities(graph)
    return parities[0] if len(set(parities)) == 1 else None


def replace_vertex(graph, vertex, bit, perm=(0, 1, 2)):
    survivors = tuple(u for u in VERTS if u != vertex)
    kept = {e: graph[EDGE_INDEX[e]] for e in combinations(survivors, 2)}
    opp_edges = tuple(
        edge_key(*(u for u in survivors if u != s)) for s in survivors
    )
    for i, s in enumerate(survivors):
        kept[edge_key(vertex, s)] = kept[opp_edges[perm[i]]] ^ bit
    return tuple(kept[e] for e in EDGES)


class TurnoverTest(TestCase):
    def test_all_64_inputs_project_to_survivor_parity(self):
        self.assertEqual(len(ALL_GRAPHS), 64)
        for g in ALL_GRAPHS:
            for v in VERTS:
                survivors = tuple(u for u in VERTS if u != v)
                surv_parity = triangle_parity(g, *survivors)
                for bit in (0, 1):
                    g2 = replace_vertex(g, v, bit)
                    for a, b in combinations(survivors, 2):
                        self.assertEqual(edge_bit(g2, a, b), edge_bit(g, a, b))
                    self.assertEqual(triangle_parities(g2), (surv_parity,) * 4)

    def test_complete_turnover_preserves_uniform_parity(self):
        uniform = tuple(g for g in ALL_GRAPHS if uniform_parity(g) is not None)
        self.assertEqual(len(uniform), 16)
        self.assertEqual(sum(uniform_parity(g) == 0 for g in uniform), 8)
        self.assertEqual(sum(uniform_parity(g) == 1 for g in uniform), 8)

        orders = tuple(permutations(VERTS))
        seed_seqs = tuple(product((0, 1), repeat=len(VERTS)))
        self.assertEqual(len(orders), 24)
        self.assertEqual(len(seed_seqs), 16)

        checked = 0
        for g in uniform:
            parity = uniform_parity(g)
            for order in orders:
                for seeds in seed_seqs:
                    cur = g
                    for v, bit in zip(order, seeds):
                        cur = replace_vertex(cur, v, bit)
                        self.assertEqual(triangle_parities(cur), (parity,) * 4)
                    checked += 1
        self.assertEqual(checked, 16 * 24 * 16)

    def test_fixed_vertex_star_covers_all_8_patterns_per_parity(self):
        all_stars = set(product((0, 1), repeat=3))
        for parity in (0, 1):
            graphs = [g for g in ALL_GRAPHS if uniform_parity(g) == parity]
            self.assertEqual(len(graphs), 8)
            for v in VERTS:
                others = tuple(u for u in VERTS if u != v)
                stars = {tuple(edge_bit(g, v, u) for u in others) for g in graphs}
                self.assertEqual(stars, all_stars)

    def test_only_opposite_edge_permutation_universally_works(self):
        perms = tuple(permutations((0, 1, 2)))
        self.assertEqual(len(perms), 6)
        uniform = tuple(g for g in ALL_GRAPHS if uniform_parity(g) is not None)

        for v in VERTS:
            survivors = tuple(u for u in VERTS if u != v)
            works_all = [
                perm
                for perm in perms
                if all(
                    triangle_parities(replace_vertex(g, v, bit, perm))
                    == (triangle_parity(g, *survivors),) * 4
                    for g in ALL_GRAPHS
                    for bit in (0, 1)
                )
            ]
            works_uniform = [
                perm
                for perm in perms
                if all(
                    triangle_parities(replace_vertex(g, v, bit, perm))
                    == (triangle_parity(g, *survivors),) * 4
                    for g in uniform
                    for bit in (0, 1)
                )
            ]
            self.assertEqual(works_all, [(0, 1, 2)])
            self.assertEqual(works_uniform, [(0, 1, 2)])

    def test_two_simultaneous_losses_leave_same_single_edge_for_either_sign(self):
        by_parity = {
            p: [g for g in ALL_GRAPHS if uniform_parity(g) == p] for p in (0, 1)
        }
        lost_pairs = tuple(combinations(VERTS, 2))
        self.assertEqual(len(lost_pairs), 6)

        for lost in lost_pairs:
            surviving_edges = tuple(
                e for e in EDGES if lost[0] not in e and lost[1] not in e
            )
            self.assertEqual(len(surviving_edges), 1)
            u, w = surviving_edges[0]
            for val in (0, 1):
                matches_0 = [g for g in by_parity[0] if edge_bit(g, u, w) == val]
                matches_1 = [g for g in by_parity[1] if edge_bit(g, u, w) == val]
                self.assertEqual(len(matches_0), 4)
                self.assertEqual(len(matches_1), 4)
                self.assertEqual(
                    {uniform_parity(g) for g in matches_0 + matches_1}, {0, 1}
                )


class LocalRecruitmentTest(TestCase):
    def test_all_shared_local_truth_tables(self):
        valid = []
        for table in product((0, 1), repeat=4):
            def succeeds(face):
                a, b, c = face
                fresh = (table[2*b+c], table[2*a+c], table[2*a+b])
                # New star 01,02,03. Opposite edges 23,13,12.
                graph = fresh + (c, b, a)
                return uniform_parity(graph) == (a ^ b ^ c)

            if all(succeeds(face) for face in product((0, 1), repeat=3)):
                valid.append(table)
        self.assertEqual(valid, [(0, 1, 1, 0), (1, 0, 0, 1)])

    def test_full_turnover_reaches_exactly_one_collective_class(self):
        for g in ALL_GRAPHS:
            parity = uniform_parity(g)
            if parity is None:
                continue
            reachable = {g}
            for v in VERTS:
                reachable = {replace_vertex(h, v, s) for h in reachable for s in (0, 1)}
            self.assertEqual(reachable, {h for h in ALL_GRAPHS if uniform_parity(h) == parity})
