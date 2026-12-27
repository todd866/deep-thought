import unittest
from itertools import permutations, product

from atlas.first_verdict import Recorder, counterexample, wheel
from atlas.verdict_depth import delayed_failure
from atlas.verdict_return import Controller, compile_audit, run


def two_blanks():
    # Failure cycles 0 -> 1 -> 3 -> 0. Success swaps 0 and 2.
    return Recorder((None, False, True, None),
                    {None: (0, 1, 2, 3), False: (1, 3, 2, 0), True: (2, 1, 0, 3)})


class ReturnTests(unittest.TestCase):
    def check(self, reader, control, caps):
        decision, n, pair = run(reader, control)
        self.assertEqual(decision, counterexample(reader, caps) is None)
        self.assertLessEqual(n, control.deadline)
        if decision:
            self.assertEqual(pair, (0, control.start))
        return decision, n

    def test_exact_return_even_with_indistinguishable_blanks(self):
        caps = {False: 1, True: 1}
        m = two_blanks()
        c = compile_audit(caps, 1)
        self.assertIsNone(counterexample(m, caps))
        self.assertTrue(self.check(m, c, caps)[0])
        word = c.tape[0][0]
        self.assertEqual(word, (None, None, False))
        # Replaying only until a blank appears can put the next test at state 3.
        q = 0
        trace = []
        for _ in range(3):
            for a in word:
                q = m.tables[a][q]
            trace.append(q)
        self.assertEqual(trace, [1, 3, 0])
        self.assertIs(m.labels[3], None)
        self.assertNotEqual(m.labels[m.tables[False][3]], False)

    def test_all_three_state_transition_tables_and_blank_start_readouts(self):
        caps = {False: 1, True: 1}
        c = compile_audit(caps, 0)
        symbols = (None, False, True)
        passed = 0
        for ps in product(permutations(range(3)), repeat=3):
            for tail in product(symbols, repeat=2):
                r = Recorder((None, *tail), dict(zip(symbols, ps)))
                passed += self.check(r, c, caps)[0]
        self.assertEqual(passed, 2)

    def test_arbitrary_initial_hidden_states_and_inverses(self):
        m = two_blanks()
        # Two unequal word lengths exercise wrap-around at either end.
        c = Controller((((False,), (None, False)),
                        ((True, None), (None, True, True))), 4, 2)
        for h, (word, _) in enumerate(c.tape):
            for args in product(range(4), range(len(word)), range(4), range(4),
                                range(c.modulus)):
                x, p, j, t, e = args
                pair = (x, (h, p, j, t, e))
                self.assertEqual(c.back(m, c.step(m, pair)), pair)
                self.assertEqual(c.step(m, c.back(m, pair)), pair)

    def test_unequal_budgets_and_failure_without_a_reset(self):
        caps = {'x': 1, 'y': 2, 'z': 3}
        c = compile_audit(caps, 1)
        self.assertTrue(self.check(wheel(caps), c, caps)[0])
        for k, s in [(1, 1), (3, 2), (10, 1)]:
            caps = {False: k, True: k}
            c = compile_audit(caps, s)
            accepted, duration = self.check(wheel(caps), c, caps)
            self.assertTrue(accepted)
            rejected, fault_duration = self.check(delayed_failure(k, s), c, caps)
            self.assertFalse(rejected)
        self.assertEqual((duration, fault_duration), (422496, 319920))
        self.assertEqual((len(c.tape), c.size, c.returns, c.deadline), (482, 22, 2, 508992))

    def test_rejects_mispreparation_and_undersized_bounds(self):
        c = compile_audit({False: 1, True: 1}, 0)
        with self.assertRaises(ValueError):
            run(two_blanks(), c)
        with self.assertRaises(ValueError):
            run(Recorder((False,), {None: (0,)}), c)
