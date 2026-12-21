"""Recover full endpoint traces and layouts from odd-tick observations."""
from itertools import product
from random import Random
import unittest
from atlas.test_slip_double import reconstruct
from atlas.test_slip_duplex import PREP
from atlas.test_slip_relays import advance


def run_trace(x, counter, bits, steps, drive):
    state = x, counter, bits
    trace = [x[-1]]
    for t in range(steps):
        cur, c, b = state
        src = drive(t, cur)
        if src is not None:
            cur = (src,) + cur[1:]
        state = advance(cur, c, b)
        trace.append(state[0][-1])
    return tuple(trace)


def recover_trace(initial, odd_phases):
    if odd_phases[0] != initial:
        trace = [initial, odd_phases[0]]
        for prev, cur in zip(odd_phases, odd_phases[1:]):
            trace.extend((prev, cur))
        return tuple(trace)
    return tuple(p for p in odd_phases for _ in range(2))


def odd_arrival(bits, tail, site):
    m = len(bits)
    x = [2, *tail]
    x[site] = 1 if site == 1 else 0
    initial = x[-1]
    state = tuple(x), 1, bits
    phase1 = None
    for t in range(5*m + 3):
        x, c, b = state
        source = 0 if t in (0, 2*(m//2)) else 2
        state = advance((source,) + x[1:], c, b)
        tick = t + 1
        if tick % 2 == 1:
            phase = state[0][-1]
            if tick == 1:
                phase1 = phase
            if phase not in PREP:
                return tick if phase1 != initial else tick - 1
    raise AssertionError("no arrival")


class Strobe(unittest.TestCase):
    def test_trace_recovery(self):
        rng = Random(137)
        for m in range(2, 7):
            n = 3*m + 2
            steps = 4*m + 3  # 4*m + 4 ticks (0 .. 4*m + 3), ending on an odd tick
            branches = set()
            for bits in product((0, 1), repeat=m):
                seq = tuple(rng.randrange(14) for _ in range(steps))
                drives = (
                    lambda t, cur: None,
                    lambda t, cur, s=seq: s[t],
                    lambda t, cur: (5*cur[0] + 3*cur[-1] + t) % 14,
                    lambda t, cur, half=2*(m//2): 0 if t in (0, half) else 2,
                )
                for drive in drives:
                    x = tuple(rng.randrange(14) for _ in range(n))
                    counter = rng.randrange(2*n)
                    full = run_trace(x, counter, bits, steps, drive)
                    odds = full[1::2]
                    branches.add(odds[0] != full[0])
                    self.assertEqual(recover_trace(full[0], odds), full)
            self.assertEqual(branches, {False, True})

    def test_odd_tick_decoder(self):
        rng = Random(271)
        for m in range(2, 7):
            for bits in product((0, 1), repeat=m):
                for _ in range(3):
                    sites = []

                    def read(j):
                        sites.append(j)
                        tail = rng.choices(PREP, k=3*m + 1)
                        return odd_arrival(bits, tail, j)

                    self.assertEqual(reconstruct(m, read), bits)
                    self.assertEqual(len(sites), m - 1)

    def test_all_schedules(self):
        # Fix both ends of a ten-update window. Every input word is allowed.
        paths = []
        for parity in (0, 1):
            for word in product((1, 7), repeat=5):
                path = [0]
                for t in range(10):
                    move = word[t//2] if t % 2 == parity else 0
                    path.append((path[-1] + move) % 14)
                paths.append(path)
        for interior in product((False, True), repeat=9):
            schedule = (True, *interior, True)
            pairs = list(zip(schedule, schedule[1:]))
            criterion = all(a or b for a, b in pairs) and any(a and b for a, b in pairs)
            records = {tuple(p for p, seen in zip(path, schedule) if seen) for path in paths}
            self.assertEqual(len(records) == len(paths), criterion, schedule)
