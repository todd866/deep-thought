"""Binary n-cube pair-sensor record: XOR of i + 1 over active zero-indexed sites."""
from itertools import combinations, product
from unittest import TestCase


def pair_record(word, n):
    acc = 0
    for i in range(n):
        if (word >> i) & 1:
            acc ^= i + 1
    return acc


def parity(word):
    return word.bit_count() & 1


class SlipPairSensorTest(TestCase):
    def test_one_and_two_distinct_flips_detected_n1_to_n10(self):
        for n in range(1, 11):
            rec = [pair_record(w, n) for w in range(1 << n)]
            bits = n.bit_length()
            self.assertEqual(set(rec), set(range(1 << bits)))
            for w, r in enumerate(rec):
                for i in range(n):
                    delta = rec[w ^ (1 << i)] ^ r
                    self.assertNotEqual(delta, 0)
                    self.assertEqual(delta, i + 1)
                for i, j in combinations(range(n), 2):
                    delta = rec[w ^ (1 << i) ^ (1 << j)] ^ r
                    self.assertNotEqual(delta, 0)
                    self.assertEqual(delta, (i + 1) ^ (j + 1))

    def test_parity_detects_single_flips_and_misses_all_pairs(self):
        for n in range(1, 11):
            par = [parity(w) for w in range(1 << n)]
            for w, p in enumerate(par):
                for i in range(n):
                    self.assertNotEqual(par[w ^ (1 << i)], p)
                for i, j in combinations(range(n), 2):
                    self.assertEqual(par[w ^ (1 << i) ^ (1 << j)], p)
        # Any 1-bit map detecting all single flips equals parity up to negation, so misses all pairs.
        for n in (2, 3):
            size = 1 << n
            single_ok = [
                c for c in product((0, 1), repeat=size)
                if all(c[w] != c[w ^ (1 << i)] for w in range(size) for i in range(n))
            ]
            self.assertEqual(len(single_ok), 2)
            for c in single_ok:
                for w in range(size):
                    for i, j in combinations(range(n), 2):
                        self.assertEqual(c[w ^ (1 << i) ^ (1 << j)], c[w])

    def test_triple_123_column_cancellation(self):
        self.assertEqual(1 ^ 2 ^ 3, 0)
        triple = (1 << 0) | (1 << 1) | (1 << 2)
        for n in range(3, 11):
            for w in range(1 << n):
                self.assertEqual(pair_record(w ^ triple, n), pair_record(w, n))

    def test_center_and_singletons_give_one_plus_n_distinct_values(self):
        for n in range(1, 11):
            rec = [pair_record(w, n) for w in range(1 << n)]
            bits = n.bit_length()
            self.assertTrue(1 << (bits - 1) < 1 + n <= 1 << bits)
            zero_ball = (0,) + tuple(1 << i for i in range(n))
            self.assertEqual([rec[v] for v in zero_ball], list(range(n + 1)))
            for center in range(1 << n):
                ball = (center,) + tuple(center ^ (1 << i) for i in range(n))
                self.assertEqual(len(ball), 1 + n)
                for u, v in combinations(ball, 2):
                    self.assertIn((u ^ v).bit_count(), (1, 2))
                self.assertEqual(len({rec[v] for v in ball}), 1 + n)
