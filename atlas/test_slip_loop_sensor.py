"""Nonlinear n=8 loop-sensor record with 1..3 flip detection and nontrivial lift holonomy."""
from itertools import combinations
from unittest import TestCase


def pair_parity(word, pair_index):
    return ((word >> (2 * pair_index)) & 1) ^ ((word >> (2 * pair_index + 1)) & 1)


def loop_record(word):
    hi = 0
    lo = 0
    for i in range(8):
        if (word >> i) & 1:
            hi ^= i // 2
            lo ^= i % 2
    u0 = pair_parity(word, 0)
    u1 = pair_parity(word, 1)
    u2 = pair_parity(word, 2)
    return (word.bit_count() & 1, hi, lo ^ (u0 & u1 & u2))


def neighbor_palettes(rec, n=8):
    return [{rec[w ^ (1 << i)] for i in range(n)} for w in range(1 << n)]


class SlipLoopSensorTest(TestCase):
    def test_one_to_three_flips_detected_exhaustively(self):
        n = 8
        rec = [loop_record(w) for w in range(1 << n)]
        expected_records = {
            (p, hi, lo) for p in (0, 1) for hi in range(4) for lo in (0, 1)
        }
        self.assertEqual(set(rec), expected_records)
        self.assertEqual(len(expected_records), 2 * n)
        for label in expected_records:
            self.assertEqual(rec.count(label), 16)

        for w, rw in enumerate(rec):
            for i in range(n):
                self.assertNotEqual(rec[w ^ (1 << i)], rw)
            for i, j in combinations(range(n), 2):
                self.assertNotEqual(rec[w ^ (1 << i) ^ (1 << j)], rw)
            for i, j, k in combinations(range(n), 3):
                self.assertNotEqual(rec[w ^ (1 << i) ^ (1 << j) ^ (1 << k)], rw)

    def test_neighbor_palettes_disjoint_and_exhaustive_on_every_edge(self):
        n = 8
        rec = [loop_record(w) for w in range(1 << n)]
        all_records = set(rec)
        self.assertEqual(len(all_records), 2 * n)
        palettes = neighbor_palettes(rec, n)

        for u in range(1 << n):
            self.assertEqual(len(palettes[u]), n)
            self.assertNotIn(rec[u], palettes[u])
            self.assertEqual(
                palettes[u],
                {(1 ^ rec[u][0], hi, lo) for hi in range(4) for lo in (0, 1)},
            )
            for e in range(n):
                v = u ^ (1 << e)
                self.assertTrue(palettes[u].isdisjoint(palettes[v]))
                self.assertEqual(palettes[u] | palettes[v], all_records)

    def test_visible_loop_0_1_5_4_0_lifts_to_returns_and_four_site_nonreturns(self):
        n = 8
        rec = [loop_record(w) for w in range(1 << n)]
        visible_words = (0, 1, 5, 4, 0)
        for a, b in zip(visible_words, visible_words[1:]):
            self.assertEqual((a ^ b).bit_count(), 1)
        visible_labels = tuple(rec[w] for w in visible_words)
        self.assertEqual(visible_labels[0], visible_labels[-1])

        starts = [w for w in range(1 << n) if rec[w] == rec[0]]
        self.assertEqual(len(starts), 16)
        self.assertIn(0, starts)

        returns = []
        nonreturns = []
        for start in starts:
            cur = start
            for target in visible_labels[1:]:
                next_words = [
                    cur ^ (1 << site)
                    for site in range(n)
                    if rec[cur ^ (1 << site)] == target
                ]
                self.assertEqual(len(next_words), 1)
                cur = next_words[0]
            self.assertEqual(rec[cur], rec[0])
            if cur == start:
                returns.append(start)
            else:
                nonreturns.append((start, cur))

        self.assertTrue(returns)
        self.assertTrue(nonreturns)
        self.assertEqual(len(returns), 8)
        self.assertEqual(len(nonreturns), 8)
        self.assertIn(0, returns)
        for start, end in nonreturns:
            self.assertEqual((start ^ end).bit_count(), 4)

    def test_four_step_label_restoring_loop_counts_from_every_input(self):
        n = 8
        rec = [loop_record(w) for w in range(1 << n)]

        for w0, r0 in enumerate(rec):
            closing = 0
            moving = 0
            for i in range(n):
                w1 = w0 ^ (1 << i)
                for j in range(n):
                    if j == i:
                        continue
                    w2 = w1 ^ (1 << j)
                    for k in range(n):
                        if k == j:
                            continue
                        w3 = w2 ^ (1 << k)
                        completions = [
                            fourth
                            for fourth in range(n)
                            if rec[w3 ^ (1 << fourth)] == r0
                        ]
                        self.assertEqual(len(completions), 1)
                        fourth = completions[0]
                        w4 = w3 ^ (1 << fourth)
                        self.assertEqual(rec[w4], r0)
                        if w4 == w0:
                            closing += 1
                            self.assertEqual((k, fourth), (i, j))
                        else:
                            moving += 1
                            self.assertEqual(len({i, j, k, fourth}), 4)
                            self.assertEqual((w0 ^ w4).bit_count(), 4)
            self.assertEqual(closing, 56)
            self.assertEqual(moving, 336)
