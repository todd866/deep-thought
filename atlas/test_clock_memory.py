"""Joint start-memory inequality for uniform cyclic clock histories."""
from itertools import product
from random import Random
import unittest

from atlas.test_clock_starts import is_start, random_noisy_cycle


def start_bits(record, e, n):
    return [int(is_start(record, s, e, n)) for s in range(len(record))]


def counts(bits, k, L):
    m = len(bits)
    hits = [i for i, bit in enumerate(bits) if bit]
    joint = sum(bits[(i + k * L) % m] for i in hits)
    streak = sum(all(bits[(i + j * L) % m] for j in range(1, k + 1)) for i in hits)
    return streak, joint


def check_memory_inequality(bits, e, n, k_max):
    w, L = 2 * e + 1, n + 2 * e + 1
    m, starts = len(bits), sum(bits)
    missing = w * m - L * starts
    for k in range(k_max + 1):
        streak, joint = counts(bits, k, L)
        if not starts - k * missing <= streak <= joint <= starts:
            raise AssertionError((e, n, m, k, streak, joint, bits))


def sharp_blocked_cycle(m, n):
    assert m >= 1 and n >= 1
    block = list(range(n + 1))
    return block * m + [n + 1]


class ClockMemoryTest(unittest.TestCase):
    def test_exhaust_small_alphabets(self):
        for e, n, m, alphabet in [(0, 1, 6, range(3)), (0, 2, 6, range(4)),
                                  (1, 3, 6, range(4)), (2, 5, 10, (2, 3))]:
            for rec in product(alphabet, repeat=m):
                check_memory_inequality(start_bits(rec, e, n), e, n, k_max=m)

    def test_noisy_cyclic_samples(self):
        rng = Random(20261221)
        for e, n in ((0, 1), (0, 3), (1, 3), (1, 5), (2, 5), (2, 8)):
            w, L = 2 * e + 1, n + 2 * e + 1
            periods = sorted({L, L + 1, 2 * L, 2 * L + 3})
            for m in periods:
                for _ in range(24):
                    rec = random_noisy_cycle(rng, m, e, n)
                    bits = start_bits(rec, e, n)
                    check_memory_inequality(bits, e, n, k_max=min(m, w + 3))

    def test_sharp_exact_blocked_cycle(self):
        for m in range(1, 7):
            for n in range(1, 6):
                rec = sharp_blocked_cycle(m, n)
                bits = start_bits(rec, 0, n)
                L = n + 1
                self.assertEqual(len(bits) - L * sum(bits), 1)
                for k in range(m + 1):
                    self.assertEqual(counts(bits, k, L), (m-k, m-k))

    def test_biased_start_negative_control(self):
        # Keep the same p as uniform by placing mass m/M at
        # the final start and all remaining mass at one failed start.
        for m in (2, 3, 4):
            n, L = 2, 3
            bits = start_bits(sharp_blocked_cycle(m, n), 0, n)
            weights = [0] * len(bits)
            weights[(m - 1) * L] = m
            weights[1] = len(bits) - m
            starts = sum(a*b for a,b in zip(weights,bits))
            joint = sum(a*bits[i]*bits[(i+L) % len(bits)] for i,a in enumerate(weights))
            self.assertEqual(starts, sum(bits))
            self.assertEqual(joint, 0)
            self.assertLess(joint, starts - (len(bits) - L * starts))
