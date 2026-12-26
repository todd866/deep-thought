"""Exhaustive exact checks for the reversible feedback-credit machine."""

from fractions import Fraction as F
from itertools import product, permutations
import unittest

try:
    from .feedback_credit import StateMachine, gini, midpoint, push, sharp_family, total_variation
except ImportError:  # direct ``python atlas/test_feedback_credit.py``
    from feedback_credit import StateMachine, gini, midpoint, push, sharp_family, total_variation


def brute(machine, word, state=0):
    """Independent word interpreter (does not call machine.transition)."""
    total = 0
    for bit in word:
        state = machine.permutations[bit][state]
        total += 1 if machine.labels[state] == bit else -1
    return state, total


class FeedbackCredit(unittest.TestCase):
    def test_exhaustive_maps_and_words(self):
        for n in range(1, 4):
            for p0 in permutations(range(n)):
                for p1 in permutations(range(n)):
                    for labels in product((0, 1), repeat=n):
                        machine = StateMachine(p0, p1, labels)
                        counts, total = [0] * n, 0
                        for word in product((0, 1), repeat=4):
                            state, score = brute(machine, word)
                            counts[state] += 1
                            total += score
                        law, actual = machine.run((1,) + (0,) * (n - 1), 4)
                        self.assertEqual(law, tuple(F(k, 16) for k in counts))
                        self.assertEqual(actual, F(total, 16))
                        self.assertLessEqual(abs(actual), n - 1)

    def test_distribution_matches_brute_words(self):
        machine = StateMachine((1, 0, 2), (0, 2, 1), (1, 0, 1))
        for steps in range(6):
            law, expected = machine.run((F(1), F(0), F(0)), steps)
            counts = [0, 0, 0]
            scores = 0
            for word in product((0, 1), repeat=steps):
                state, score = brute(machine, word)
                counts[state] += 1
                scores += score
            self.assertEqual(law, tuple(F(count, 2 ** steps) for count in counts))
            self.assertEqual(expected, F(scores, 2 ** steps))

    def test_gini_tv_bound_for_all_small_maps_and_nonuniform_laws(self):
        for n in range(2, 5):
            laws = [tuple(F(x, 3) for x in masses) for masses in product(range(4), repeat=n)
                    if sum(masses) == 3]
            for p0 in permutations(range(n)):
                for p1 in permutations(range(n)):
                    for p in laws:
                        q0, q1 = push(p, p0), push(p, p1)
                        nxt = midpoint(q0, q1)
                        self.assertLessEqual(total_variation(q0, q1), gini(p) - gini(nxt))

    def test_arbitrary_sorted_preparation_exhausts_spread(self):
        for n in range(1, 9):
            machine = sharp_family(n)
            p = tuple(F(2 * (n - i), n * (n + 1)) for i in range(n))
            for _ in range(12):
                q, score, distance, drop = machine.fair_step(p)
                self.assertEqual(score, p[0] - p[-1])
                self.assertEqual(score, distance)
                self.assertEqual(score, drop)
                self.assertEqual(q, tuple(sorted(q, reverse=True)))
                self.assertLessEqual(gini(q), (1 - F(1, n*n)) * gini(p))
                p = q

    def test_uniform_and_biased_controls(self):
        machine = StateMachine((0, 1), (1, 0), (1, 1))
        self.assertEqual(machine.expected_credit((F(1, 2), F(1, 2))), 0)
        # With biased bits a constant answer can score forever.
        self.assertEqual(machine.run((1, 0), 10, (F(1, 4), F(3, 4)))[1], 5)
        with self.assertRaises(ValueError):
            machine.expected_credit((1, 0), (1, 1))

    def test_nonuniform_input_weights(self):
        machine = StateMachine((1, 0), (0, 1), (1, 0))
        p = (F(1, 3), F(2, 3))
        self.assertEqual(machine.evolve(p, (F(1, 4), F(3, 4))), (F(5, 12), F(7, 12)))
        self.assertEqual(machine.expected_credit(p, (F(1, 4), F(3, 4))), F(-1, 3))

    def test_sharp_family_identity_and_m8_sample(self):
        for m in range(1, 9):
            machine = sharp_family(m)
            p = (F(1),) + (F(0),) * (m - 1)
            total = F(0)
            for _ in range(20):
                p, credit, _, _ = machine.fair_step(p)
                total += credit
                self.assertEqual(total, 2 * sum(F(i) * mass for i, mass in enumerate(p)))
            self.assertLessEqual(total, m - 1)
        machine = sharp_family(8)
        p, total = machine.run((F(1),) + (F(0),) * 7, 8)
        self.assertEqual(p, (F(35, 128), F(7, 32), F(7, 32), F(7, 64), F(7, 64), F(1, 32), F(1, 32), F(1, 128)))
        self.assertEqual(total, F(233, 64))

    def test_m1_is_zero_and_limit_is_m_minus_one(self):
        self.assertEqual(sharp_family(1).run((F(1),), 100)[1], 0)
        for m in range(2, 9):
            machine = sharp_family(m)
            _, total = machine.run((F(1),) + (F(0),) * (m - 1), 20 * m)
            self.assertLess(F(m - 1) - total, F(1, 2 ** m))


if __name__ == "__main__":
    unittest.main()
