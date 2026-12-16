"""Exact fibre sweeps, reversible replay and sensor limitations."""
from collections import Counter
from fractions import Fraction as F
import unittest

if __package__:
    from .phase_choice import (apply_pulses, kernel, observe, probe, pulses,
                               section, side_label, state, step, undo)
else:
    from phase_choice import (apply_pulses, kernel, observe, probe, pulses,
                              section, side_label, state, step, undo)


class ChoiceTests(unittest.TestCase):
    def test_all_hidden_starts(self):
        for k in (2, 3, 4):
            m = k-1
            target = set(kernel(k))
            self.assertEqual(len(target), m**(k+1))
            for e in (state([0]*k), state(F(i+3, 17) for i in range(k))):
                r = section(e)
                self.assertEqual(observe(r), e)
                blind, labelled, labels = Counter(), Counter(), Counter()
                for h in target:
                    x = state(a+b for a, b in zip(r, h))
                    self.assertEqual(observe(x), e)
                    j = side_label(probe(x[0], k), e)
                    labels[j] += 1
                    for label, output in ((0, blind), (j, labelled)):
                        tape = pulses(e, label)
                        end = apply_pulses(x, tape)
                        output[end] += 1
                        replay = end
                        for p in reversed(tape):
                            replay = undo(replay, p)
                        self.assertEqual(replay, x)
                self.assertEqual(blind, Counter(target))
                self.assertEqual(labels, Counter({j:m**k for j in range(m)}))
                self.assertEqual(labelled, Counter({h:m for h in target
                                                    if all((a*m)%1==0 for a in h)}))

    def test_actual_observation_delay(self):
        for k in range(2, 10):
            x = state(F(i+1, 37) for i in range(k))
            series = [x[0]]
            for _ in range(2*k):
                x = step(x)
                series.append(x[0])
            errors = state(series[i]-(k+1)*series[i+k]+k*series[i+k+1] for i in range(k))
            for _ in range(2*k):
                errors = step(errors)
            self.assertEqual(errors, observe(x))
            label = side_label(probe(x[0], k), errors)
            result = apply_pulses(x, pulses(errors, label))
            self.assertTrue(all((a*(k-1))%1 == 0 for a in result))

    def test_continuity_failure(self):
        # Adjacent error measurements across the section seam give distant lifts.
        for n in (100, 10000, 1000000):
            a = section((F(1, n), 0, 0, 0))
            b = section((F(-1, n), 0, 0, 0))
            d = (a[0]-b[0])%1
            self.assertGreater(min(d, 1-d), F(1, 3))

    def test_adaptive_blind_control(self):
        k = 4
        x = state(F(i+2, 23) for i in range(k))
        y = state(a+F(1, 9) for a in x)
        memory = F(0)
        for t in range(16):
            self.assertEqual(observe(x), observe(y))
            memory = (memory+observe(x)[t%k])%1
            x, y = step(x, memory), step(y, memory)
            self.assertNotEqual(x, y)
            self.assertEqual(((y[0]-x[0])*3)%1, F(1, 3))
