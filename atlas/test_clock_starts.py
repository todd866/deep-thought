"""Tests for successful clock start density and sliding-window bounds."""
from random import Random
import unittest


def is_start(record, s, e, n):
    m = len(record)
    return all(abs(record[(s + i) % m] - i) <= e for i in range(n + 1))


def avoids_band(mask, w, n):
    return not any(mask & (mask >> d) for d in range(w, n + 1))


def random_noisy_cycle(rng, m, e, n):
    resets = set(rng.sample(range(m), rng.randint(1, max(1, m // max(1, n)))))
    record, age = [0] * m, rng.randrange(n + e + 1)
    for t in range(2 * m):
        idx = t % m
        age = 0 if idx in resets else age + 1
        record[idx] = max(0, age - e + rng.randint(-1, 1))
    return record


class ClockStartsTest(unittest.TestCase):
    def test_exhaustive_binary_masks(self):
        cases = (
            (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
            (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
            (2, 5), (2, 6), (2, 7),
            (3, 7),
        )
        for e, n in cases:
            w = 2 * e + 1
            self.assertGreaterEqual(n, w)
            length = n + w
            low_mask = (1 << length) - 1
            max_c0 = max_c1 = max_pair = 0
            hit_xor = set()
            for mask in range(1 << (length + 1)):
                if not avoids_band(mask, w, n):
                    continue
                c0 = (mask & low_mask).bit_count()
                c1 = (mask >> 1).bit_count()
                xor = (mask & 1) ^ ((mask >> length) & 1)
                total = c0 + c1 + xor
                self.assertLessEqual(c0, w)
                self.assertLessEqual(c1, w)
                self.assertLessEqual(total, 2 * w)
                max_c0, max_c1, max_pair = max(max_c0, c0), max(max_c1, c1), max(max_pair, total)
                if total == 2 * w:
                    hit_xor.add(xor)
            self.assertEqual((max_c0, max_c1, max_pair), (w, w, 2 * w))
            self.assertEqual(hit_xor, {0, 1})

    def test_cyclic_permutation_exact_starts(self):
        for e in range(6):
            w = 2 * e + 1
            for n in (w, w + 1, w + 4, 2 * w + 3):
                length = n + w
                readings = [max(0, z - e) for z in range(length)]
                self.assertTrue(all(v >= 0 for v in readings))
                starts = [s for s in range(length) if is_start(readings, s, e, n)]
                self.assertEqual(starts, list(range(w)))

    def test_random_cyclic_clock_records(self):
        rng, seen_positive = Random(20261221), 0
        for e, n in ((0, 1), (0, 3), (1, 3), (1, 5), (2, 5), (2, 8), (3, 7)):
            w, length = 2 * e + 1, n + 2 * e + 1
            periods = sorted({1, max(1, w - 1), w, n, length, length + 1, 2 * length, 2 * length + 3})
            for m in periods:
                records = [[rng.randrange(n + e + 1) for _ in range(m)] for _ in range(12)]
                records += [random_noisy_cycle(rng, m, e, n) for _ in range(12)]
                for rec in records:
                    self.assertTrue(all(v >= 0 for v in rec))
                    bits = [int(is_start(rec, s, e, n)) for s in range(m)]
                    k = sum(bits)
                    seen_positive += int(k > 0)
                    for s, bit in enumerate(bits):
                        if bit:
                            self.assertFalse(any(bits[(s + d) % m] for d in range(w, n + 1)))
                    counts = [sum(bits[(t + j) % m] for j in range(length)) for t in range(m)]
                    xors = [bits[t] ^ bits[(t + length) % m] for t in range(m)]
                    for t in range(m):
                        self.assertLessEqual(counts[t], w)
                        self.assertLessEqual(counts[t] + counts[(t + 1) % m] + xors[t], 2 * w)
                    self.assertLessEqual(k * length, w * m)
                    self.assertLessEqual(2 * k * length + sum(xors), 2 * w * m)
                    if w <= m <= n:
                        self.assertEqual(k, 0)
        self.assertGreater(seen_positive, 100)
