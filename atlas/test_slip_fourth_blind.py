"""Fourth-site blind spots forced by saturated triple-sensor records."""
from itertools import combinations
from unittest import TestCase

from atlas.test_slip_triple_sensor import triple_record


def neighbor_palettes(rec, n):
    return [{rec[w ^ (1 << i)] for i in range(n)} for w in range(1 << n)]


class SlipFourthBlindTest(TestCase):
    def test_every_triple_has_unique_distinct_fourth_completion_n4_n8(self):
        for n in (4, 8):
            rec = [triple_record(w, n) for w in range(1 << n)]
            self.assertEqual(len(set(rec)), 2 * n)
            for w, rw in enumerate(rec):
                for i, j, k in combinations(range(n), 3):
                    flipped = w ^ (1 << i) ^ (1 << j) ^ (1 << k)
                    completions = [
                        l for l in range(n) if rec[flipped ^ (1 << l)] == rw
                    ]
                    self.assertEqual(len(completions), 1)
                    fourth = completions[0]
                    self.assertNotIn(fourth, (i, j, k))
                    self.assertEqual(fourth, i ^ j ^ k)
                    self.assertEqual((w ^ (flipped ^ (1 << fourth))).bit_count(), 4)

    def test_n8_has_exactly_14_invisible_four_sets_per_word(self):
        n = 8
        rec = [triple_record(w, n) for w in range(1 << n)]
        expected = tuple(
            quad
            for quad in combinations(range(n), 4)
            if (quad[0] ^ quad[1] ^ quad[2] ^ quad[3]) == 0
        )
        self.assertEqual(len(expected), 14)
        for w, rw in enumerate(rec):
            invisible = tuple(
                (i, j, k, l)
                for i, j, k, l in combinations(range(n), 4)
                if rec[w ^ (1 << i) ^ (1 << j) ^ (1 << k) ^ (1 << l)] == rw
            )
            self.assertEqual(len(invisible), 14)
            self.assertEqual(invisible, expected)

    def test_n5_unsaturated_counterexample_missing_completion(self):
        n = 5
        rec = [triple_record(w, n) for w in range(1 << n)]
        all_records = set(rec)
        self.assertEqual(len(all_records), 16)
        self.assertGreater(len(all_records), 2 * n)

        palettes = neighbor_palettes(rec, n)
        for u in range(1 << n):
            self.assertEqual(len(palettes[u]), n)
            for e in range(n):
                v = u ^ (1 << e)
                self.assertTrue(palettes[u].isdisjoint(palettes[v]))
                self.assertEqual(len(palettes[u] | palettes[v]), 2 * n)
                self.assertLess(len(palettes[u] | palettes[v]), len(all_records))

        # Concrete triple (0, 1, 4) needs index 0 ^ 1 ^ 4 = 5, absent at n = 5.
        missing_triples = tuple(
            triple for triple in combinations(range(n), 3) if 4 in triple
        )
        self.assertIn((0, 1, 4), missing_triples)
        self.assertEqual(len(missing_triples), 6)
        for w, rw in enumerate(rec):
            for i, j, k in missing_triples:
                flipped = w ^ (1 << i) ^ (1 << j) ^ (1 << k)
                completions = [
                    l for l in range(n) if rec[flipped ^ (1 << l)] == rw
                ]
                self.assertEqual(completions, [])
            invisible = tuple(
                (i, j, k, l)
                for i, j, k, l in combinations(range(n), 4)
                if rec[w ^ (1 << i) ^ (1 << j) ^ (1 << k) ^ (1 << l)] == rw
            )
            self.assertEqual(invisible, ((0, 1, 2, 3),))

    def test_neighbor_palettes_disjoint_and_exhaustive_on_every_edge_n4_n8(self):
        for n in (4, 8):
            rec = [triple_record(w, n) for w in range(1 << n)]
            all_records = set(rec)
            self.assertEqual(len(all_records), 2 * n)
            palettes = neighbor_palettes(rec, n)
            for u in range(1 << n):
                self.assertEqual(len(palettes[u]), n)
                for e in range(n):
                    v = u ^ (1 << e)
                    self.assertTrue(palettes[u].isdisjoint(palettes[v]))
                    self.assertEqual(palettes[u] | palettes[v], all_records)
