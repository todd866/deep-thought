import unittest
from itertools import product

from atlas.repair_observer import compile_trace, reference
from atlas.repair_probes import device


class ObserverTests(unittest.TestCase):
    def check_family(self, n, period, profiles, *, exhaustive=False):
        flags, probes = reference(n, period)
        for quiet in (False, True):
            control = compile_trace(flags, probes, initial_quiet=quiet)
            self.assertEqual(control.size, flags[1:].count(False) + quiet)
            self.assertEqual(len(control.pulses), n)
            self.assertIs(control.signal(False, 0), None if quiet else True)
            for profile in profiles:
                blank, gate = device(n, period, profile)
                inverse = {y: x for x, y in gate.items()}
                if exhaustive:
                    for pair in product(gate, range(control.size)):
                        self.assertEqual(control.back(inverse, control.step(gate, pair)), pair)
                # The deadline and known pulse times are used only by the test.
                # No time index, phase, fault or hidden state enters the control law.
                pair = (blank, 0)
                hits = []
                for i in range(len(flags) - 1):
                    if pair[1] in control.pulses:
                        hits.append(i)
                    new = control.step(gate, pair)
                    self.assertEqual(control.back(inverse, new), pair)
                    pair = new
                    result = control.signal(pair[0][0], pair[1])
                    if result is not None:
                        break
                self.assertIs(result, not profile)
                count = (profile & -profile).bit_length() if profile else n
                self.assertEqual(hits, sorted(probes)[:count])
                if profile:
                    self.assertEqual(i, hits[-1])
                else:
                    self.assertEqual(i + 1, len(flags) - 1)
                    self.assertEqual(pair, (blank, control.target))

    def test_small_profiles_and_off_path_inverses(self):
        for n in range(2, 7):
            for period in range(2, n + 1):
                if n % period == 0:
                    self.check_family(n, period, range(1 << n), exhaustive=True)

    def test_full_window(self):
        flags, probes = reference(28, 4)
        self.assertEqual((len(flags) - 1, flags[1:].count(False), len(probes)),
                         (14758, 4066, 28))
        self.check_family(28, 4, [0, (1 << 28) - 1, 0x5555555, 0xAAAAAAA]
                          + [1 << i for i in range(28)])

    def test_trace_criterion(self):
        # Independent search for a pulse assignment constant while stalled.
        for t in range(1, 7):
            for middle in product((False, True), repeat=t-1):
                flags = (False, *middle, False)
                for word in product((False, True), repeat=t):
                    probes = {i for i, p in enumerate(word) if p}
                    passes = all(not flags[i+1] for i in probes)
                    consistent = all(word[i-1] == word[i] for i in range(1, t) if flags[i])
                    if not (passes and consistent):
                        with self.assertRaises(ValueError):
                            compile_trace(flags, probes)
                        continue
                    controller = compile_trace(flags, probes)
                    q = 0
                    for i, flag in enumerate(flags[1:]):
                        self.assertEqual(q in controller.pulses, word[i])
                        q = (q + (not flag)) % controller.size
                        self.assertIs(controller.signal(flag, q), True if i+1 == t else None)

    def test_extra_stalls_and_drift(self):
        # Repeated mismatches preserve the mask. One extra clear event can
        # move a probe, so the prefix assumption cannot be dropped.
        flags = [False, True, False, False]
        control = compile_trace(flags, {2})
        self.assertEqual(control, compile_trace([False] + [True]*70 + [False, False], {71}))
        drift = [False, True, False, False, False]
        self.assertNotEqual(control, compile_trace(drift, {3}))
        q = 0
        for i, flag in enumerate(drift[1:]):
            if q in control.pulses:
                break
            q = (q + (not flag)) % control.size
        self.assertEqual(i, 2)  # One update before the intended probe at 3.
        self.assertIs(control.signal(False, 0), True)
        self.assertIs(control.signal(True, 0), None)
        self.assertIs(control.signal(True, 1), False)

    def test_nonclosing_and_invalid_inputs(self):
        for flags, pulses in [([], []), ([False], []), ([True, False], []),
                              ([False, True], []), ([False, False], [1]),
                              ([False, False], [-1]), ([False, False], [False])]:
            with self.assertRaises(ValueError):
                compile_trace(flags, pulses)
