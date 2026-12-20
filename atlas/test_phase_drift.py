"""Check shared-offset witnesses and joint count encoding with exact fractions."""
from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase

from atlas.test_phase_order import channels


def witness(n, k, r=F(1, 5), s=F(2, 5)):
    step = min(r, s)/(n+1)
    drift = k*step
    assert 0 <= drift <= s
    word, reports = [], []
    for i in range(n):
        y = -(i+1)*step
        plus = y+drift >= 0
        state = (1, -1, 1) if plus else (-1, 1, 1)
        gate, diff, total = channels(*state)
        assert abs(gate-y) <= r
        word.append(state)
        reports.append((y, total if plus else diff))
    return tuple(word), tuple(reports)


class PhaseDriftTest(TestCase):
    def test_same_records(self):
        for n in (0, 1, 5, 100):
            examples = [witness(n, k) for k in range(n+1)]
            self.assertEqual(len({w for w, _ in examples}), n+1)
            self.assertEqual(len({y for _, y in examples}), 1)

    def test_tied_reports(self):
        for reports in product((-1, 0, 1), repeat=4):
            labels = {tuple(y+e >= 0 for y in reports) for e in range(-2, 3)}
            self.assertEqual(len(labels), len({sum(v) for v in labels}))

    def test_joint_cost(self):
        for sizes, bits in [([100], 7), ([10]*10, 35), ([1]*100, 100), ([2, 3, 5], 7)]:
            self.assertEqual((prod(n+1 for n in sizes)-1).bit_length(), bits)

    def test_arbitrarily_small_jitter(self):
        for eps in (F(1, 10), F(1, 10**30)):
            records = {}
            for offsets in product((-eps, eps), repeat=6):
                signs = tuple(1 if e >= 0 else -1 for e in offsets)
                outputs = tuple(channels(a, -a, 1)[2 if a > 0 else 1] for a in signs)
                records.setdefault(outputs, set()).add(signs)
            self.assertEqual(len(records[(0,)*6]), 64)
