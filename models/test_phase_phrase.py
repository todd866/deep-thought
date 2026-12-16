"""Compare the projected optimization against physical pulse replay."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_choice import state, step
    from .phase_grid import distance
    from .phase_phrase import best_plan, minimum_survivors, profiles, scores
else:
    from phase_choice import state, step
    from phase_grid import distance
    from phase_phrase import best_plan, minimum_survivors, profiles, scores


def replay(x, seed, commands):
    y = seed
    worst = F(0)
    for tick, p in enumerate(commands, 1):
        x, y = step(x, p), step(y)
        if tick >= len(x):
            worst = max(worst, distance([a-b for a, b in zip(x, y)]))
    return worst


class PhraseTests(unittest.TestCase):
    def test_finite_cover(self):
        self.assertEqual([minimum_survivors(t) for t in range(4, 10)],
                         [16, 10, 4, 2, 1, 0])

    def test_sharp_deadline(self):
        x = state(F(i, 64) for i in (3, 1, 7, 56))
        for t, count, numerator in zip(range(4, 10), [16, 11, 6, 3, 1, 0],
                                       [1, 2, 3, 5, 7, 9]):
            costs = list(scores(x, 8, t))
            self.assertEqual(len(costs), 81)
            self.assertEqual(sum(v <= F(1, 24) for v, _ in costs), count)
            cost, y, pulses = best_plan(x, 8, t)
            self.assertEqual(cost, F(numerator, 192))
            self.assertEqual(len(pulses), t)
            self.assertTrue(all(p*8 in range(8) for p in pulses))
            self.assertEqual(replay(x, y, pulses), cost)

    def test_all_pulse_sequences(self):
        x = state([F(1, 9), F(4, 13), F(3, 8)])
        for n in (2, 3):
            for cost, y in scores(x, n, 5):
                actual = min(replay(x, y, pulses) for pulses in
                             product([F(j, n) for j in range(n)], repeat=5))
                self.assertEqual(cost, actual)

    def test_boundary_of_eight_simplex(self):
        x = state(F(i, 160) for i in (1, 13, 13, 140))
        rows = list(profiles(x, 8, 9))
        self.assertEqual(len(rows), 81)
        faces = set()
        for errors, seed in rows:
            mask = sum(1 << i for i, e in enumerate(errors) if e <= F(1, 24))
            faces.update(s for s in range(512) if s & mask == s)
            # Replay each profile using direct minimization over physical actions.
            current, ref = x, seed
            for error in errors:
                ref = step(ref)
                moves = [step(current, F(i, 8)) for i in range(8)]
                current = min(moves, key=lambda z: distance([z[-1]-ref[-1]]))
                self.assertEqual(distance([current[-1]-ref[-1]]), error)
        self.assertEqual(faces, set(range(511)))
        self.assertEqual(min(max(e) for e, _ in rows), F(21, 480))
        for i, count in enumerate([1, 1, 3, 1, 1, 1, 3, 1, 1]):
            costs = [max(e[:i]+e[i+1:]) for e, _ in rows]
            self.assertEqual(sum(c <= F(1, 24) for c in costs), count)
            self.assertEqual(min(costs), F(17 if i == 8 else 19, 480))

    def test_partial_word(self):
        with self.assertRaises(ValueError):
            best_plan([0]*4, 8, 3)
