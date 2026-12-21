"""Cyclic clock gate inequality against a proposed register map."""
from random import Random
import unittest

from atlas.test_clock_starts import is_start, random_noisy_cycle


def start_bits(record, e, n):
    m = len(record)
    return [int(is_start(record, s, e, n)) for s in range(m)]


def gate_image(g, symbols):
    return {g(x) for x in symbols}


def check_gate(record, register, e, n, g):
    """Successful starts outside image(g) are bounded by unused slots plus gate errors."""
    w = 2 * e + 1
    L = n + w
    m = len(record)
    bits = start_bits(record, e, n)
    starts = sum(bits)
    img = gate_image(g, set(register))
    outside = sum(1 for i in range(m) if bits[i] and register[i] not in img)
    errors = sum(
        1
        for i in range(m)
        if bits[i] and bits[(i + L) % m] and g(register[i]) != register[(i + L) % m]
    )
    deficit = w * m - L * starts
    false_zeros = sum(v == 0 and not b for v, b in zip(record, bits))
    if e == 0 and false_zeros > deficit:
        raise AssertionError((record, false_zeros, deficit))
    rhs = deficit + errors
    if outside > rhs:
        raise AssertionError((e, n, m, outside, rhs, errors, starts, bits, record, register))
    return outside, deficit, errors

def exact_cyclic_record(n, e):
    w = 2 * e + 1
    length = n + w
    return [max(0, z - e) for z in range(length)]


def sharp_blocked_cycle(m, n):
    block = list(range(n + 1))
    return block * m + [n + 1]


def countdown_register(bits, m):
    reg = [0] * len(bits)
    k = 0
    for i, bit in enumerate(bits):
        if bit:
            reg[i] = m - 1 - k
            k += 1
    return reg


class ClockGateTest(unittest.TestCase):
    def test_deterministic_cyclic_permutation(self):
        for e in range(6):
            w = 2 * e + 1
            for n in (w, w + 1, w + 4, 2 * w + 3):
                rec = exact_cyclic_record(n, e)
                self.assertEqual(check_gate(rec, rec, e, n, lambda x: x), (0, 0, 0))

    def test_random_cyclic_samples(self):
        rng = Random(20261221)
        for e, n in ((0, 1), (0, 3), (1, 3), (1, 5), (2, 5), (2, 8), (3, 7)):
            w, L = 2 * e + 1, n + 2 * e + 1
            periods = sorted({1, max(1, w - 1), w, n, L, L + 1, 2 * L, 2 * L + 3})
            for m in periods:
                for _ in range(8):
                    rec = random_noisy_cycle(rng, m, e, n)
                    reg = [rng.randrange(4) for _ in rec]
                    check_gate(rec, reg, e, n, lambda x: x // 2)
                for _ in range(8):
                    rec = [rng.randrange(n + e + 1) for _ in range(m)]
                    reg = [rng.randrange(4) for _ in rec]
                    check_gate(rec, reg, e, n, lambda x: x // 2)

    def test_saturated_exact_with_binary_reset_errors(self):
        for n in range(1, 8):
            rec = list(range(n+1)) * 2
            reg = [0]*(n+1) + [1]*(n+1)
            self.assertEqual(check_gate(rec, reg, 0, n, lambda _: 0), (1, 0, 1))
            self.assertEqual(check_gate(rec, reg, 0, n, lambda x: 1-x), (0, 0, 0))

    def test_all_false_zeros(self):
        for n in range(1, 6):
            self.assertEqual(check_gate([0], [0], 0, n, lambda x: x), (0, 1, 0))

    def test_sharp_countdown_gate(self):
        g = lambda x: max(0, x - 1)
        for m in range(2, 8):
            for n in range(1, 6):
                rec = sharp_blocked_cycle(m, n)
                bits = start_bits(rec, 0, n)
                reg = countdown_register(bits, m)
                self.assertEqual(check_gate(rec, reg, 0, n, g), (1, 1, 0))
