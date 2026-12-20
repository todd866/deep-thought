"""Binary n-cube triple-sensor record: (word parity, XOR of active 0-indexed sites)."""
from itertools import combinations
from unittest import TestCase


def triple_record(word, n):
    acc = 0
    for i in range(n):
        if (word >> i) & 1:
            acc ^= i
    return (word.bit_count() & 1, acc)


class SlipTripleSensorTest(TestCase):
    def test_one_to_three_distinct_flips_detected_n1_to_n10(self):
        for n in range(1, 11):
            rec = [triple_record(w, n) for w in range(1 << n)]
            bits = 1 + (n - 1).bit_length()
            self.assertEqual(
                set(rec),
                {(p, x) for p in (0, 1) for x in range(1 << (bits - 1))},
            )
            for w, (rp, rx) in enumerate(rec):
                for i in range(n):
                    p, x = rec[w ^ (1 << i)]
                    self.assertNotEqual((p, x), (rp, rx))
                    self.assertEqual((p ^ rp, x ^ rx), (1, i))
                for i, j in combinations(range(n), 2):
                    p, x = rec[w ^ (1 << i) ^ (1 << j)]
                    self.assertNotEqual((p, x), (rp, rx))
                    self.assertEqual((p ^ rp, x ^ rx), (0, i ^ j))
                for i, j, k in combinations(range(n), 3):
                    p, x = rec[w ^ (1 << i) ^ (1 << j) ^ (1 << k)]
                    self.assertNotEqual((p, x), (rp, rx))
                    self.assertEqual((p ^ rp, x ^ rx), (1, i ^ j ^ k))

    def test_quad_0123_four_site_cancellation(self):
        self.assertEqual(0 ^ 1 ^ 2 ^ 3, 0)
        quad = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
        for n in range(4, 11):
            rec = [triple_record(w, n) for w in range(1 << n)]
            for w in range(1 << n):
                self.assertEqual(rec[w ^ quad], rec[w])

    def test_double_star_has_diameter_at_most_3_and_2n_distinct_records(self):
        for n in range(1, 11):
            rec = [triple_record(w, n) for w in range(1 << n)]
            bits = 1 + (n - 1).bit_length()
            self.assertTrue(1 << (bits - 1) < 2 * n <= 1 << bits)
            singletons = tuple(1 << i for i in range(n))
            double_star = singletons + tuple(v ^ (1 << 0) for v in singletons)
            self.assertEqual(len(set(double_star)), 2 * n)
            expected = {(p, i) for p in (0, 1) for i in range(n)}
            self.assertEqual({rec[v] for v in double_star}, expected)
            self.assertEqual(
                max((u ^ v).bit_count() for u, v in combinations(double_star, 2)),
                min(n, 3),
            )
            for center in range(1 << n):
                shifted = tuple(center ^ v for v in double_star)
                self.assertEqual(len(set(shifted)), 2 * n)
                for u, v in combinations(shifted, 2):
                    self.assertIn((u ^ v).bit_count(), (1, 2, 3))
                self.assertEqual(len({rec[v] for v in shifted}), 2 * n)
