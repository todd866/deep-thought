import unittest
from itertools import permutations, product

from atlas.first_verdict import Recorder, counterexample, wheel
from atlas.verdict_depth import certify, delayed_failure, first_error, trial_count, trials


class VerdictDepthTests(unittest.TestCase):
    def test_every_admissible_prefix_is_covered(self):
        for caps, d in [({0: 2}, 3), ({'a': 2, 'b': 1, 'c': 3}, 2),
                        ({True: 3, False: 2}, 3)]:
            suite = list(trials(caps, d))
            self.assertEqual(len(suite), trial_count(caps, d))
            self.assertEqual(len({w for w, _ in suite}), len(suite))
            actual = {(word[:n], expected[n]) for word, expected in suite
                      for n in range(len(word)+1)}
            target = set()
            for n in range(max(caps.values())+d+1):
                for w in product((None, *caps), repeat=n):
                    first = next((c for c in w if c is not None), None)
                    if first is None:
                        allowed = n <= d
                    else:
                        hits = w.count(first)
                        allowed = hits <= caps[first] and n-hits <= d
                    if allowed:
                        target.add((w, first))
            self.assertEqual(actual, target)
            self.assertTrue(certify(wheel(caps), caps, d-1))

    def test_all_four_state_transition_tables(self):
        # Fix the blank and representatives of each verdict. The spare may
        # display any of the three labels. Missing labels fail straight trials.
        caps = {False: 1, True: 1}
        symbols = (None, False, True)
        checked = 0
        for maps in product(permutations(range(4)), repeat=3):
            for spare_label in symbols:
                m = Recorder(symbols + (spare_label,), dict(zip(symbols, maps)))
                self.assertEqual(certify(m, caps, 1), counterexample(m, caps) is None)
                checked += 1
        self.assertEqual(checked, 41472)

    def test_sharp_length_and_depth(self):
        for k, s in [(1, 0), (1, 1), (2, 3), (3, 4), (6, 2), (10, 1), (10, 2)]:
            caps = {False: k, True: k}
            bad = delayed_failure(k, s)
            witness = (False,)*k + (True,)*(s+1)
            self.assertEqual(len(bad.labels), 2*k+1+s)
            self.assertIsNone(first_error(bad, caps, s))
            self.assertEqual(counterexample(bad, caps), witness)
            self.assertEqual(first_error(bad, caps, s+1), witness)
            self.assertFalse(certify(bad, caps, s))

    def test_initial_silence_is_an_interruption(self):
        # Silent preparation can move among hidden blanks. With one silent
        # step the next write still works. With two it fails.
        m = Recorder((None, None, None, True, True),
                     {None: (1, 2, 0, 3, 4), True: (3, 4, 2, 0, 1)})
        self.assertEqual(tuple(m.run((True, None, None))), (None, True, True, True))
        self.assertIsNone(first_error(m, {True: 1}, 1))
        self.assertEqual(first_error(m, {True: 1}, 2), (None, None, True))
        self.assertFalse(certify(m, {True: 1}, 3))

    def test_trial_counts_and_guard(self):
        caps = {True: 10, False: 10}
        self.assertEqual([trial_count(caps, i) for i in range(1, 4)], [42, 482, 4002])
        with self.assertRaises(ValueError):
            certify(delayed_failure(10, 1), caps, 0)
        with self.assertRaises(ValueError):
            certify(wheel({True: 1}), caps, 1)
        for bad, d in [({}, 1), ({None: 2}, 0), ({False: 0}, 0), (caps, -1)]:
            with self.assertRaises(ValueError):
                trial_count(bad, d)
