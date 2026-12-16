"""Exact checks for the measurement plan and the unread-register control."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

if __package__:
    from . import square_record as game
else:
    import square_record as game


class SquareTests(unittest.TestCase):
    def test_measurement_contexts(self):
        for lines, devices, parity in ((game.GRID, game.ROWS, 1),
                                       (zip(*game.GRID), game.COLS, -1)):
            for line, device in zip(lines, devices):
                a, b, c = line
                for op in line:
                    self.assertEqual(op, tuple(zip(*op)))
                    self.assertEqual(game.mul(op, op), game.ONE)
                for p, q in product(line, repeat=2):
                    self.assertEqual(game.mul(p, q), game.mul(q, p))
                self.assertEqual(game.mul(game.mul(a, b), c), game.scale(parity, game.ONE))
                self.assertEqual(len(device), 4)
                for outcome, p in device.items():
                    self.assertEqual(prod(outcome), parity)
                    self.assertEqual(game.mul(p, p), game.scale(4, p))
                    self.assertEqual(sum(p[i][i] for i in game.BASIS), 4)
                    for op, sign in zip(line, outcome):
                        self.assertEqual(game.mul(op, p), game.scale(sign, p))
                self.assertEqual(game.matrix(lambda i, j: sum(p[i][j] for p in device.values())),
                                 game.scale(4, game.ONE))

    def test_each_overlap_coefficient(self):
        # Extract the coefficient of each entry of an arbitrary branch
        # Gram matrix directly from the two sets of outcome projectors.
        flips = ((0, 0, 0), (2, 1, 3), (2, 1, 3))
        for i, j in product(game.QUESTIONS, repeat=2):
            for x, y in product(game.BASIS, repeat=2):
                coefficient = sum(p[x][y] * q[x][y]
                                  for a, p in game.ROWS[i].items()
                                  for b, q in game.COLS[j].items() if a[j] == b[i])
                self.assertEqual(F(coefficient, 64),
                                 F(int(x == y) + int(x ^ flips[i][j] == y), 8))

    def test_complete_local_answers_unchanged(self):
        for tag in product(game.BASIS, repeat=4):
            for i, j in product(game.QUESTIONS, repeat=2):
                law = game.joint(tag, i, j)
                self.assertTrue(all(v >= 0 for v in law.values()))
                self.assertEqual(sum(law.values()), 1)
                for side, outcomes in enumerate((game.ROWS[i], game.COLS[j])):
                    marginal = Counter()
                    for answers, prob in law.items():
                        marginal[answers[side]] += prob
                    self.assertEqual(marginal, {answer: F(1, 4) for answer in outcomes})

    def test_history_and_reversal(self):
        blank = (0, 0, 0, 0)
        self.assertEqual(game.scores(blank), (1,) * 9)
        for tag in product(game.BASIS, repeat=4):
            self.assertEqual(game.write(tag, game.write(tag)), blank)
        self.assertEqual(game.scores(game.write((0, 1, 2, 3))), (1,) * 3 + (F(1, 2),) * 6)
        self.assertEqual(game.rate(game.write((0, 0, 1, 1))), F(7, 9))
        self.assertEqual(game.rate(game.write((0, 0, 0, 1))), F(5, 6))

    def test_all_label_maps(self):
        self.assertEqual(game.audit(), {F(2, 3): 24, F(13, 18): 144, F(7, 9): 36,
                                        F(5, 6): 48, F(1): 4})

    def test_best_classical_pair(self):
        rows = list(product(game.ROWS[0], repeat=3))
        cols = list(product(game.COLS[0], repeat=3))
        scores = [sum(a[i][j] == b[j][i] for i, j in product(game.QUESTIONS, repeat=2))
                  for a, b in product(rows, cols)]
        self.assertEqual(len(scores), 4096)
        self.assertEqual(max(scores), 8)


if __name__ == "__main__":
    unittest.main()
