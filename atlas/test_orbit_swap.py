"""Tests for the reversible involutive orbit-swap label update on phase towers."""
from math import floor, log2
from random import Random
import unittest


def log_tag(t): return (t + 1).bit_length() - 1
def skip_tag(t): return 2 * log_tag(t)
def log_horizon(l): return (1 << (l + 1)) - 1
def skip_horizon(l): return (1 << (l // 2 + 1)) - 1


SCHEMES = ((log_tag, log_horizon, 1), (skip_tag, skip_horizon, 2))


def est_age(l, x, horizon):
    h = horizon(l)
    return max(0, x[2 * h + 1] - x[2 * h])


def propose(l, x, tag, horizon):
    t = est_age(l, x, horizon)
    a, b = tag(t), tag(t + 1)
    return b if l == a else a if l == b else l


def update(l, x, tag, horizon):
    p = propose(l, x, tag, horizon)
    return p if propose(p, x, tag, horizon) == l else l


def shift(x, bit, sign=1):
    return tuple((v + sign * (1 + i % 2 + bit)) % (2 * i + 3) for i, v in enumerate(x))


def step(l, x, bit, tag, horizon):
    return update(l, x, tag, horizon), shift(x, bit, 1)


def unstep(l, x, bit, tag, horizon):
    prev = shift(x, bit, -1)
    return update(l, prev, tag, horizon), prev


class OrbitSwapTest(unittest.TestCase):
    def test_schedules_and_horizons(self):
        for t in range(1030):
            self.assertEqual(log_tag(t), floor(log2(t + 1)))
            self.assertEqual(skip_tag(t), 2 * floor(log2(t + 1)))
        for tag, horizon, _ in SCHEMES:
            for l in range(10):
                h = horizon(l)
                self.assertGreater(tag(h), l)
                self.assertTrue(all(tag(t) <= l for t in range(h)))

    def test_global_invertibility_arbitrary_states(self):
        rng = Random(4201)
        rand_x = [tuple(rng.randrange(2 * i + 3) for i in range(512)) for _ in range(25)]
        for tag, horizon, jump in SCHEMES:
            sat_swap = list(rand_x[0]); sat_swap[2:4], sat_swap[6:8] = [3, 3], [5, 2]
            reject = list(rand_x[1]); reject[2:4], reject[6:8] = [0, 0], [0, 10]
            sat_swap, reject = tuple(sat_swap), tuple(reject)
            self.assertEqual(est_age(jump, sat_swap, horizon), 0)
            self.assertEqual((update(0, sat_swap, tag, horizon), update(jump, sat_swap, tag, horizon)), (jump, 0))
            self.assertEqual((propose(0, reject, tag, horizon), update(0, reject, tag, horizon)), (jump, 0))
            self.assertEqual(propose(3, sat_swap, tag, horizon), 3)
            for x in [sat_swap, reject, *rand_x]:
                for l in range(7 * jump):
                    for bit in (0, 1):
                        self.assertEqual(unstep(*step(l, x, bit, tag, horizon), bit, tag, horizon), (l, x))
                        self.assertEqual(step(*unstep(l, x, bit, tag, horizon), bit, tag, horizon), (l, x))
            bits = (0, 1, 1, 0, 1)
            for l in range(jump + 1):
                cl, cx = l, rand_x[l]
                for bit in bits: cl, cx = step(cl, cx, bit, tag, horizon)
                for bit in reversed(bits): cl, cx = unstep(cl, cx, bit, tag, horizon)
                self.assertEqual((cl, cx), (l, rand_x[l]))

    def test_prepared_runs_follow_schedule(self):
        rng = Random(913)
        short = ((0,) * 260, (1,) * 260, (0, 1) * 130, tuple(rng.randrange(2) for _ in range(260)))
        long_bits = (0,) * 300 + (1,) * 300 + tuple(rng.randrange(2) for _ in range(450))
        for tag, horizon, jump in SCHEMES:
            for bits, width in [(b, 1024) for b in short] + [(long_bits, 4096)]:
                l, x = tag(0), (0,) * width
                seen, pauses, jumps, pause = [l], [], [], 1
                for t, bit in enumerate(bits):
                    self.assertEqual(l, tag(t))
                    nl, x = step(l, x, bit, tag, horizon)
                    if nl == l: pause += 1
                    else: pauses.append(pause); jumps.append(nl - l); pause = 1
                    l = nl; seen.append(l)
                self.assertEqual(l, tag(len(bits)))
                self.assertEqual(jumps, [jump] * log_tag(len(bits)))
                if jump == 2: self.assertTrue(all(v % 2 == 0 for v in seen))
                if len(bits) == len(long_bits): self.assertGreaterEqual(max(pauses), 512)
                for bit in reversed(bits): l, x = unstep(l, x, bit, tag, horizon)
                self.assertEqual((l, x), (tag(0), (0,) * width))
