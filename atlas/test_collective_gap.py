"""Exact checks for collective-bit gap and same-class cut distance on binary edge words."""
from itertools import combinations
from math import comb
import unittest


def complete_edges(n):
    return tuple(combinations(range(n), 2))


def edge_word(edges, c, x_mask):
    word = 0
    for k, (i, j) in enumerate(edges):
        if c ^ ((x_mask >> i) & 1) ^ ((x_mask >> j) & 1):
            word |= 1 << k
    return word


def class_words(n, edges):
    """Return (C_0, C_1) where each word has edge bits c XOR x_i XOR x_j."""
    c0 = set()
    all_ones = (1 << len(edges)) - 1
    for x_mask in range(1 << n):
        c0.add(edge_word(edges, 0, x_mask))
    c1 = {w ^ all_ones for w in c0}
    return c0, c1


def min_monochromatic_edges(n, edges):
    return min(
        sum(((x_mask >> i) & 1) == ((x_mask >> j) & 1) for i, j in edges)
        for x_mask in range(1 << n)
    )


def min_nonempty_edge_cut(n, edges):
    cuts = [
        cut
        for x_mask in range(1 << n)
        if (cut := sum(((x_mask >> i) & 1) != ((x_mask >> j) & 1) for i, j in edges)) > 0
    ]
    return min(cuts)


def all_pairs_distances(c0, c1):
    opp = min((u ^ v).bit_count() for u in c0 for v in c1)
    same0 = min((u ^ v).bit_count() for u, v in combinations(c0, 2))
    same1 = min((u ^ v).bit_count() for u, v in combinations(c1, 2))
    return opp, same0, same1


class CollectiveGapTest(unittest.TestCase):
    def test_opposite_and_same_class_distance_identities(self):
        graphs = [
            ("K3", 3, complete_edges(3)),
            ("K4", 4, complete_edges(4)),
            ("K5", 5, complete_edges(5)),
            ("K6", 6, complete_edges(6)),
            ("P4", 4, ((0, 1), (1, 2), (2, 3))),
            ("C4", 4, ((0, 1), (1, 2), (2, 3), (0, 3))),
            ("C5", 5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))),
            ("C6", 6, ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))),
            ("K1,4", 5, ((0, 1), (0, 2), (0, 3), (0, 4))),
            ("diamond", 4, ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3))),
            ("K3+K2", 5, ((0, 1), (1, 2), (0, 2), (3, 4))),
            ("K3+K3", 6, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))),
            (
                "K3-bridge-K3",
                6,
                ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3)),
            ),
        ]
        for name, n, edges in graphs:
            with self.subTest(graph=name):
                c0, c1 = class_words(n, edges)
                # Direct c=1 generation matches complementing C_0.
                direct_c1 = {edge_word(edges, 1, x) for x in range(1 << n)}
                self.assertEqual(c1, direct_c1)

                opp, same0, same1 = all_pairs_distances(c0, c1)
                mono = min_monochromatic_edges(n, edges)
                cut = min_nonempty_edge_cut(n, edges)

                self.assertEqual(opp, mono)
                self.assertEqual(same0, cut)
                self.assertEqual(same1, cut)
                if mono == 0:
                    self.assertEqual(c0, c1)
                else:
                    self.assertTrue(c0.isdisjoint(c1))

    def test_complete_graphs_n3_to_n12(self):
        for n in range(3, 13):
            with self.subTest(n=n):
                edges = complete_edges(n)
                all_ones = (1 << len(edges)) - 1
                inc = [0] * n
                for k, (i, j) in enumerate(edges):
                    bit = 1 << k
                    inc[i] |= bit
                    inc[j] |= bit

                # Every single-vertex incidence mask equals edge_word(edges, 0, 1 << v),
                # so XORing them over mask << 1 produces w(0, x) for all bipartitions.
                for v in range(n):
                    self.assertEqual(inc[v], edge_word(edges, 0, 1 << v))

                cuts = [0] * (1 << (n - 1))
                for mask in range(1, 1 << (n - 1)):
                    lsb = mask & -mask
                    v = lsb.bit_length()  # vertex in 1..n-1
                    cuts[mask] = cuts[mask ^ lsb] ^ inc[v]

                c0 = set(cuts)
                c1 = {w ^ all_ones for w in c0}
                self.assertEqual(len(c0), 1 << (n - 1))
                self.assertTrue(c0.isdisjoint(c1))

                if n <= 6:
                    direct_c0, direct_c1 = class_words(n, edges)
                    self.assertEqual(c0, direct_c0)
                    self.assertEqual(c1, direct_c1)

                # Since C_0 is a linear subspace and C_1 = 1 XOR C_0, pairwise distances
                # equal weights in C_1 (opposite c) and C_0 \ {0} (same c).
                opp_min = min(w.bit_count() for w in c1)
                same_min = min(w.bit_count() for w in c0 if w)
                expected_opp = comb(n, 2) - (n * n) // 4
                expected_same = n - 1

                self.assertEqual(opp_min, expected_opp)
                self.assertEqual(same_min, expected_same)

    def test_six_vertex_topology_comparison(self):
        c6 = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))
        two_tri = ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))
        bridged = two_tri + ((2, 3),)

        # C6 vs two disjoint triangles: both 6 vertices, 6 edges, 2-regular, cut 2,
        # yet opposite-c distance is 0 on C6 (collapsed) vs 2 on K3 + K3.
        c6_0, c6_1 = class_words(6, c6)
        tt_0, tt_1 = class_words(6, two_tri)
        br_0, br_1 = class_words(6, bridged)

        c6_opp, c6_same, _ = all_pairs_distances(c6_0, c6_1)
        tt_opp, tt_same, _ = all_pairs_distances(tt_0, tt_1)
        br_opp, br_same, _ = all_pairs_distances(br_0, br_1)

        self.assertEqual((len(c6_0), c6_opp, c6_same), (32, 0, 2))
        self.assertEqual(c6_0, c6_1)

        self.assertEqual((len(tt_0), tt_opp, tt_same), (16, 2, 2))
        self.assertTrue(tt_0.isdisjoint(tt_1))

        # Adding one bridge connects the triangles (|C_0| doubles 16 -> 32), keeps
        # opposite-c gap at 2, and drops the same-c min distance from 2 to 1.
        self.assertEqual((len(br_0), br_opp, br_same), (32, 2, 1))
        self.assertTrue(br_0.isdisjoint(br_1))

        self.assertEqual(min_monochromatic_edges(6, c6), 0)
        self.assertEqual(min_monochromatic_edges(6, two_tri), 2)
        self.assertEqual(min_monochromatic_edges(6, bridged), 2)
        self.assertEqual(min_nonempty_edge_cut(6, c6), 2)
        self.assertEqual(min_nonempty_edge_cut(6, two_tri), 2)
        self.assertEqual(min_nonempty_edge_cut(6, bridged), 1)

    def test_three_triangles_preserve_memory_across_a_fragile_bridge(self):
        edges = tuple(e for start in (0, 3, 6)
                      for e in combinations(range(start, start + 3), 2)) + ((2, 3), (5, 6))
        self.assertEqual(all_pairs_distances(*class_words(9, edges)), (3, 1, 1))
        # Complement every latent bit in the last triangle. Only its bridge changes.
        self.assertEqual(edge_word(edges, 0, 0b111000000), 1 << 10)

    def test_exhaustive_corrupted_words_at_n5(self):
        n = 5
        edges = complete_edges(n)
        m = len(edges)
        self.assertEqual(m, 10)

        c0, c1 = class_words(n, edges)
        code = {w: 0 for w in c0} | {w: 1 for w in c1}
        self.assertEqual(len(c0), 16)
        self.assertEqual(len(c1), 16)
        self.assertEqual(len(code), 32)

        opp, same0, same1 = all_pairs_distances(c0, c1)
        self.assertEqual((opp, same0, same1), (4, 4, 4))

        # 1. Exhaust all 1024 binary words in {0, 1}^10.
        by_dist = {0: 0, 1: 0, 2: 0, 3: 0}
        unique_nearest = 0
        for word in range(1 << m):
            d_min = min((word ^ cw).bit_count() for cw in code)
            nearest = [(cw, c) for cw, c in code.items() if (word ^ cw).bit_count() == d_min]
            by_dist[d_min] = by_dist.get(d_min, 0) + 1
            if d_min <= 1:
                self.assertEqual(len(nearest), 1)
                unique_nearest += 1
            else:
                self.assertGreater(len(nearest), 1)

        self.assertEqual(sum(by_dist.values()), 1 << m)
        self.assertEqual(by_dist[0], 32)
        self.assertEqual(by_dist[1], 32 * m)
        self.assertEqual(unique_nearest, 32 + 32 * m)

        # 2. Every single-edge corruption of every codeword uniquely recovers both word and c.
        single_corruptions = set()
        for cw, c in code.items():
            for bit in range(m):
                corrupted = cw ^ (1 << bit)
                self.assertNotIn(corrupted, code)
                single_corruptions.add(corrupted)

                d_same_other = min(
                    (corrupted ^ h).bit_count()
                    for h, hc in code.items()
                    if hc == c and h != cw
                )
                d_opp = min(
                    (corrupted ^ h).bit_count()
                    for h, hc in code.items()
                    if hc != c
                )
                self.assertEqual((corrupted ^ cw).bit_count(), 1)
                self.assertGreaterEqual(d_same_other, 3)
                self.assertGreaterEqual(d_opp, 3)
        self.assertEqual(len(single_corruptions), 32 * m)

        # 3. Every two-edge corruption is detected (distance 2) and ambiguous for c.
        for cw, c in code.items():
            for b1, b2 in combinations(range(m), 2):
                corrupted = cw ^ (1 << b1) ^ (1 << b2)
                d_min = min((corrupted ^ h).bit_count() for h in code)
                self.assertEqual(d_min, 2)
                nearest_classes = {
                    hc for h, hc in code.items() if (corrupted ^ h).bit_count() == 2
                }
                self.assertEqual(nearest_classes, {0, 1})


if __name__ == "__main__":
    unittest.main()
