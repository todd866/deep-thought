"""Exact checks for edge-disjoint triangle voting on complete tripartite graphs K_{q,q,q}."""
from itertools import combinations
from math import comb
import unittest


def vertex_a(q, i):
    return i


def vertex_b(q, j):
    return q + j


def vertex_c(q, k):
    return 2 * q + k


def tripartite_edges(q):
    """Return all 3*q^2 undirected edges of K_{q,q,q} in canonical (u < v) order."""
    ab = ((vertex_a(q, i), vertex_b(q, j)) for i in range(q) for j in range(q))
    ac = ((vertex_a(q, i), vertex_c(q, k)) for i in range(q) for k in range(q))
    bc = ((vertex_b(q, j), vertex_c(q, k)) for j in range(q) for k in range(q))
    return tuple(ab) + tuple(ac) + tuple(bc)


def partition_triangles(q):
    """Return the q^2 triangles (A_i, B_j, C_{(i+j) mod q}) as (i, j, edge-triple)."""
    return tuple(
        (
            i,
            j,
            (
                (vertex_a(q, i), vertex_b(q, j)),
                (vertex_a(q, i), vertex_c(q, (i + j) % q)),
                (vertex_b(q, j), vertex_c(q, (i + j) % q)),
            ),
        )
        for i in range(q)
        for j in range(q)
    )


def edge_word(edges, c, x_mask):
    """Encode edge labels c XOR x_u XOR x_v as a bitmask over edges."""
    word = 0
    for idx, (u, v) in enumerate(edges):
        if c ^ ((x_mask >> u) & 1) ^ ((x_mask >> v) & 1):
            word |= 1 << idx
    return word


def triangle_index_triples(q, edges):
    edge_index = {e: idx for idx, e in enumerate(edges)}
    return tuple(
        (edge_index[e1], edge_index[e2], edge_index[e3])
        for _, _, (e1, e2, e3) in partition_triangles(q)
    )


def triangle_parities(word, tri_indices):
    return tuple(
        ((word >> i1) ^ (word >> i2) ^ (word >> i3)) & 1
        for i1, i2, i3 in tri_indices
    )


def strict_majority(bits):
    ones = sum(bits)
    total = len(bits)
    if 2 * ones > total:
        return 1
    if 2 * ones < total:
        return 0
    return None


def min_monochromatic_edges(n, edges):
    return min(
        sum(((colour >> u) & 1) == ((colour >> v) & 1) for u, v in edges)
        for colour in range(1 << n)
    )


class TriangleVoteTest(unittest.TestCase):
    def test_triangles_partition_edges_and_read_collective_bit(self):
        for q in (1, 2, 3, 4):
            with self.subTest(q=q):
                edges = tripartite_edges(q)
                tris = partition_triangles(q)
                self.assertEqual(len(edges), 3 * q * q)
                self.assertEqual(len(set(edges)), 3 * q * q)
                self.assertEqual(len(tris), q * q)

                used = [e for _, _, triple in tris for e in triple]
                self.assertEqual(len(used), 3 * q * q)
                self.assertEqual(len(set(used)), 3 * q * q)
                self.assertEqual(set(used), set(edges))

                tri_idx = triangle_index_triples(q, edges)
                for c in (0, 1):
                    # Spot-check non-trivial latent assignment as well as all-zero.
                    for x_mask in (0, (1 << (3 * q)) - 1, 0b101010101010 & ((1 << (3 * q)) - 1)):
                        word = edge_word(edges, c, x_mask)
                        self.assertEqual(triangle_parities(word, tri_idx), (c,) * (q * q))

    def test_q2_exhaustive_latent_assignments_and_up_to_one_error(self):
        q = 2
        edges = tripartite_edges(q)
        tri_idx = triangle_index_triples(q, edges)
        m = len(edges)
        self.assertEqual(m, 12)

        checked = 0
        for c in (0, 1):
            for x_mask in range(1 << (3 * q)):
                base = edge_word(edges, c, x_mask)
                self.assertEqual(triangle_parities(base, tri_idx), (c,) * 4)
                self.assertEqual(strict_majority(triangle_parities(base, tri_idx)), c)
                checked += 1

                for err_bit in range(m):
                    parities = triangle_parities(base ^ (1 << err_bit), tri_idx)
                    self.assertEqual(parities.count(c), 3)
                    self.assertEqual(strict_majority(parities), c)
                    checked += 1

        self.assertEqual(checked, 2 * (1 << 6) * (1 + m))

        # Two errors in distinct triangles produce a 2-2 tie.
        tie_word = edge_word(edges, 0, 0) ^ (1 << 0) ^ (1 << 1)
        self.assertIsNone(strict_majority(triangle_parities(tie_word, tri_idx)))

    def test_q3_all_zero_latent_assignment_errors_through_weight_4(self):
        q = 3
        edges = tripartite_edges(q)
        tri_idx = triangle_index_triples(q, edges)
        m = len(edges)
        self.assertEqual(m, 27)

        # Gauge invariance: all 2^9 latent assignments produce identical uncorrupted parities.
        for c in (0, 1):
            for x_mask in range(1 << (3 * q)):
                self.assertEqual(
                    triangle_parities(edge_word(edges, c, x_mask), tri_idx),
                    (c,) * 9,
                )

        expected_patterns = sum(comb(m, w) for w in range(5))
        self.assertEqual(expected_patterns, 20854)

        for c in (0, 1):
            base = edge_word(edges, c, 0)
            checked = 0
            for weight in range(5):
                for flipped in combinations(range(m), weight):
                    err = 0
                    for idx in flipped:
                        err |= 1 << idx
                    self.assertEqual(
                        strict_majority(triangle_parities(base ^ err, tri_idx)),
                        c,
                    )
                    checked += 1
            self.assertEqual(checked, expected_patterns)

        # Weight 5 in distinct triangles flips the total majority.
        five_err = 0b11111  # first five AB edges lie in five distinct triangles
        self.assertEqual(
            strict_majority(triangle_parities(edge_word(edges, 0, 0) ^ five_err, tri_idx)),
            1,
        )

    def test_distance_D_equals_q_squared_for_q_up_to_4(self):
        for q in (1, 2, 3, 4):
            with self.subTest(q=q):
                edges = tripartite_edges(q)
                d = min_monochromatic_edges(3 * q, edges)
                self.assertEqual(d, q * q)

                # Explicit witness: colour A and B with 0, C with 1 (only AB edges monochromatic).
                ab_zero_c_one = ((1 << q) - 1) << (2 * q)
                witness = sum(
                    ((ab_zero_c_one >> u) & 1) == ((ab_zero_c_one >> v) & 1)
                    for u, v in edges
                )
                self.assertEqual(witness, q * q)

    def test_q3_row_majority_fails_on_top_left_2x2_ab_errors_while_total_succeeds(self):
        q = 3
        edges = tripartite_edges(q)
        edge_index = {e: idx for idx, e in enumerate(edges)}
        tri_idx = triangle_index_triples(q, edges)

        corrupted_ab = (
            (vertex_a(q, 0), vertex_b(q, 0)),
            (vertex_a(q, 0), vertex_b(q, 1)),
            (vertex_a(q, 1), vertex_b(q, 0)),
            (vertex_a(q, 1), vertex_b(q, 1)),
        )
        err_mask = 0
        for e in corrupted_ab:
            err_mask |= 1 << edge_index[e]
        self.assertEqual(err_mask.bit_count(), 4)

        for c in (0, 1):
            for x_mask in (0, 0b101100110):
                corrupted = edge_word(edges, c, x_mask) ^ err_mask
                parities = triangle_parities(corrupted, tri_idx)
                grid = [parities[i * q : (i + 1) * q] for i in range(q)]

                row_majorities = [strict_majority(row) for row in grid]
                self.assertEqual(row_majorities, [c ^ 1, c ^ 1, c])
                self.assertEqual(strict_majority(row_majorities), c ^ 1)

                # Flat majority across all 9 triangles succeeds (5 correct vs 4 wrong).
                self.assertEqual(parities.count(c), 5)
                self.assertEqual(parities.count(c ^ 1), 4)
                self.assertEqual(strict_majority(parities), c)


if __name__ == "__main__":
    unittest.main()
