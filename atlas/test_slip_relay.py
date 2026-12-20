"""Finite graph and cyclic-box checks for slip relay coloring and pairGrid."""
from itertools import combinations, product
from unittest import TestCase

# Neighbours can share a box. The complement is the conflict cycle.
C5 = tuple((i, (i + 1) % 5) for i in range(5))


def has_triangle(n, edges):
    s = {(min(u, v), max(u, v)) for u, v in edges}
    return any((a, b) in s and (b, c) in s and (a, c) in s
               for a, b, c in combinations(range(n), 3))


def is_k_colorable(n, edges, k):
    return any(all(c[u] != c[v] for u, v in edges)
               for c in product(range(k), repeat=n))


def pair_anchors(k1, k2):
    base = 0 if k1 == 0 else 4
    off = ((0, 0), (0, 2), (2, 0), (3, 3))[k2]
    return base + off[0], base + off[1]


class SlipRelayTest(TestCase):
    def test_four_vertex_non_bipartite_implies_triangle(self):
        all_edges = list(combinations(range(4), 2))
        checked = non_bip = 0
        for mask in range(1 << len(all_edges)):
            edges = [e for idx, e in enumerate(all_edges) if (mask >> idx) & 1]
            bipartite = is_k_colorable(4, edges, 2)
            tri = has_triangle(4, edges)
            self.assertEqual(not bipartite, tri)
            non_bip += not bipartite
            checked += 1
        self.assertEqual(checked, 64)
        self.assertGreater(non_bip, 0)

    def test_five_cycle_triangle_free_needs_three_colors(self):
        conflicts = [(i,j) for i,j in combinations(range(5), 2) if j-i in (2,3)]
        self.assertFalse(has_triangle(5, conflicts))
        self.assertFalse(is_k_colorable(5, conflicts, 2))
        self.assertTrue(is_k_colorable(5, conflicts, 3))
        self.assertFalse(has_triangle(5, C5))
        self.assertFalse(is_k_colorable(5, C5, 2))
        self.assertTrue(is_k_colorable(5, C5, 3))

    def test_pair_of_five_cycles_covered_by_eight_cyclic_boxes(self):
        adj = {frozenset(e) for e in C5}
        grid = set(product(range(5), repeat=2))
        boxes = []
        for k1, k2 in product(range(2), range(4)):
            a1, a2 = pair_anchors(k1, k2)
            xs = {x for x in range(5) if (x - a1) % 5 < 2}
            ys = {y for y in range(5) if (y - a2) % 5 < 2}
            self.assertIn(frozenset(xs), adj)
            self.assertIn(frozenset(ys), adj)
            boxes.append(set(product(xs, ys)))
        self.assertEqual(len({frozenset(b) for b in boxes}), 8)
        self.assertEqual(set().union(*boxes), grid)
        self.assertTrue(all(set().union(*(boxes[:i] + boxes[i + 1:])) < grid
                            for i in range(8)))
