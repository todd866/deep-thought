import unittest
from itertools import permutations, product

from atlas.first_verdict import (
    Recorder, audit_trace, counterexample, extra_state, passes, trials, wheel,
)


class FirstVerdictTests(unittest.TestCase):
    def test_all_three_state_machines(self):
        # Every readout and every triple of permutations, with initial state 0.
        symbols = (None, False, True)
        caps = {False: 1, True: 1}
        checked = passed = 0
        for tables in product(permutations(range(3)), repeat=3):
            for labels in product(symbols, repeat=3):
                r = Recorder(labels, dict(zip(symbols, tables)))
                short = passes(r, caps)
                self.assertEqual(short, counterexample(r, caps) is None)
                checked += 1
                if short:
                    passed += 1
                    self.assertEqual(r.tables[None], (0, 1, 2))
                    for v in (False, True):
                        i = labels.index(v)
                        self.assertEqual(r.tables[v][0], i)
                        self.assertEqual(r.tables[v][i], 0)
                        self.assertEqual(r.tables[not v][i], i)
        self.assertEqual((checked, passed), (5832, 2))

    def test_canonical_unequal_and_long_waits(self):
        for caps in ({False: 10, True: 10}, {'no': 1, 'yes': 4, 'later': 7}, {0: 1}):
            r = wheel(caps)
            self.assertEqual(len(r.labels), 1 + sum(caps.values()))
            self.assertEqual(len(list(trials(caps))), 1 + len(caps) * sum(caps.values()))
            self.assertTrue(passes(r, caps))
            self.assertIsNone(counterexample(r, caps))
            for a, k in caps.items():
                others = (None, *(b for b in caps if b != a))
                word = ((a,) + others * 100) * k
                self.assertEqual(tuple(r.run(word + (a,))), (None,) + (a,)*len(word) + (None,))

    def test_extra_state_defeats_single_insertions(self):
        for k in (1, 2, 3, 10, 28):
            caps = {False: k, True: k}
            r = extra_state(k)
            self.assertEqual(len(r.labels), 2*k+2)
            self.assertTrue(passes(r, caps))
            self.assertEqual(counterexample(r, caps), (False,)*k + (True, True))

    def test_closed_audit_and_recorder(self):
        r = wheel({False: 10, True: 10})
        lap = 14758
        for i, (signal, held) in enumerate(audit_trace(28, 4, 0, r, 12*lap), 1):
            self.assertIs(signal, True if i % lap == 0 else None)
            self.assertIs(held, True if (i // lap) % 11 else None)

    def test_failing_audit_without_external_stop(self):
        r = wheel({False: 10, True: 10})
        for profile in (1, 1 << 27, (1 << 28) - 1):
            first = None
            repeats = 0
            for signal, held in audit_trace(28, 4, profile, r, 30000):
                if first is None:
                    first = signal
                if signal is False:
                    repeats += 1
                if repeats > 10:
                    self.assertIsNone(held)
                    break
                self.assertIs(held, first)
            self.assertIs(first, False)

    def test_invalid_states(self):
        for bad in ({None: 1}, {0: 0}, {'x': True}, {'x': -1}):
            with self.assertRaises(ValueError):
                wheel(bad)
        with self.assertRaises(ValueError):
            Recorder((None, False), {False: (1, 1)})
