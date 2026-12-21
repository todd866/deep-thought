"""Counts for the feedback-delay boundary, independent of Lean evaluation."""
from itertools import product
from random import Random
import unittest


def block(start, sensors):
    logs = set()
    for word in product((1, 7), repeat=8):
        x = start
        bits = []
        for sensor, move in zip(sensors, word):
            x = (x+move) % 14
            bits.append(sensor[x])
        logs.add((tuple(bits), x))
    return logs


class ExtraEndpoint(unittest.TestCase):
    def test_single_block(self):
        rng = Random(221)
        for a in range(14):
            parity = tuple((x-a) % 7 % 2 for x in range(14))
            self.assertEqual(len(block(a, [parity]*8)), 255)
            for _ in range(12):
                sensors = [rng.choices((0, 1), k=14) for _ in range(8)]
                self.assertLessEqual(len(block(a, sensors)), 255)

    def test_genie_sharp(self):
        # A fresh anchor at each disclosed boundary achieves 255^n.
        counts = {3: 1}
        for n in range(1, 5):
            nxt = {}
            for a, count in counts.items():
                parity = tuple((x-a) % 7 % 2 for x in range(14))
                for bits, end in block(a, [parity]*8):
                    nxt[end] = nxt.get(end, 0) + count
            self.assertEqual(sum(nxt.values()), 255**n)
            counts = nxt


class DelayBoundary(unittest.TestCase):
    def test_six_move_feedback(self):
        # The sensor sees the phase reconstructed from the available prefix.
        for start in range(14):
            for word in product((1, 7), repeat=10):
                actual = start
                decoded = [start]
                for t, move in enumerate(word, 1):
                    actual = (actual + move) % 14
                    anchor = decoded[max(0, t-6)]
                    bit = (actual-anchor) % 7 % 2
                    candidate = (decoded[-1]+1) % 14
                    decoded.append(candidate if (candidate-anchor) % 7 % 2 == bit
                                   else (decoded[-1]+7) % 14)
                    self.assertEqual(decoded[-1], actual)

    def test_seven_move_feedback(self):
        # Exhaust two blocks. The sensor depends on both time and all
        # available readings. No extra phase or move information is supplied.
        states = {(1, ()): 1}
        for t in range(1, 17):
            nxt = {}
            for (x, bits), count in states.items():
                old = bits[:max(0, t-7)]
                key = sum((i+1)*b for i, b in enumerate(old)) + 3*t
                for move in (1, 7):
                    y = (x + move) % 14
                    bit = (y - key) % 7 % 2
                    entry = y, bits + (bit,)
                    nxt[entry] = nxt.get(entry, 0) + count
            states = nxt
            if t % 8 == 0:
                self.assertEqual(sum(states.values()), 2**t)
                self.assertLessEqual(len(states), 255**(t//8))
