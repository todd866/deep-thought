"""Exhaustive small profile and single-cycle checks with physical toggles."""

import unittest

from atlas.repair_probes import audit, device, observe, plan


def stream(gate, state, period):
    out = []
    for _ in range(len(gate)):
        out.append(observe(state, period))
        state = gate[state]
    return out


def possible_starts(gate, n, period):
    """Try all clear configurations without assuming a known blank."""
    def valid(x):
        first = x
        for age in range(n + 1):
            if observe(x, period) != (False, (-age) % period):
                return False
            x = gate[x]
        for i in range(n):
            x = first
            for age in range(n):
                bit, h = x
                x = gate[bit ^ (age == i), h]
                if observe(x, period) != (False, (-age - 1) % period):
                    return False
        return True
    return {x for x in gate if valid(x)}


class ProbeTests(unittest.TestCase):
    def check_profile(self, n, period, profile, timing, reference):
        start, gate = device(n, period, profile)
        self.assertEqual(set(gate), set(gate.values()))
        x = start
        visited = set()
        for _ in range(len(gate)):
            visited.add(x)
            x = gate[x]
        self.assertEqual(visited, set(gate))
        self.assertEqual(x, start)
        self.assertEqual(stream(gate, start, period), reference)
        self.assertEqual(possible_starts(gate, n, period), set() if profile else {start})

        pulses = 0

        def update(flip):
            nonlocal x, pulses
            bit, h = x
            pulses += flip
            x = gate[bit ^ flip, h]
            return observe(x, period)

        expected = (profile & -profile).bit_length() or None
        self.assertEqual(audit(update, timing), expected)
        self.assertEqual(pulses, expected or n)
        if not profile:
            self.assertEqual(x, start)

    def test_all_profiles(self):
        for n in range(2, 7):
            for period in range(2, n + 1):
                if n % period:
                    continue
                b, base = device(n, period, 0)
                reference = stream(base, b, period)
                timing = plan(n, period)
                traces = {}
                for profile in range(1 << n):
                    self.check_profile(n, period, profile, timing, reference)
                    x, gate = device(n, period, profile)
                    for i in range(n):
                        hit = gate[True, x[1]]
                        chosen = bool(profile & (1 << i))
                        self.assertIs(hit[0], chosen)
                        movie = stream(gate, hit, period)
                        self.assertEqual(movie, traces.setdefault((i, chosen), movie))
                        x = gate[x]

    def test_28_times(self):
        b, base = device(28, 4, 0)
        self.assertEqual(len(base), 820)
        timing = plan(28, 4)
        reference = stream(base, b, 4)
        for profile in [0, (1 << 28) - 1, 0x5555555, 0xAAAAAAA] + [1 << i for i in range(28)]:
            self.check_profile(28, 4, profile, timing, reference)

    def test_last_instant_only(self):
        x, working = device(28, 4, 0)
        _, broken = device(28, 4, 1 << 27)
        for i in range(28):
            self.assertEqual(working[x], broken[x])
            a, b = working[True, x[1]], broken[True, x[1]]
            self.assertFalse(a[0])
            if i == 27:
                self.assertTrue(b[0])
            else:
                self.assertEqual(stream(working, a, 4), stream(broken, b, 4))
            x = working[x]

    def test_invalid(self):
        for args in [(3, 2, 0), (3, 1, 0), (4, 2, 16), (4, 2, -1)]:
            with self.assertRaises(ValueError):
                device(*args)
