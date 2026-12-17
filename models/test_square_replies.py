from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from . import square_record as game, square_replies as scan
else:
    import square_record as game, square_replies as scan


def laws(edge, value, phases):
    # One off-diagonal pair plus the unit diagonal. Contract signed projectors.
    x, y = edge
    a, b = phases[x]
    c, d = phases[y]
    cross = (a*c+b*d)*value[0] - (a*d-b*c)*value[1]
    return [{(u, v): F(sum(p[k][k]*q[k][k] for k in range(4))
                        + 2*cross*p[x][y]*q[x][y], 64)
             for u, p in game.ROWS[1].items() for v, q in col.items()}
            for col in game.COLS]


class ReplyTests(unittest.TestCase):
    def test_all_coordinates(self):
        for edge, value in product(combinations(range(4), 2), ((1, 0), (0, 1), (0, -1))):
            blank = laws(edge, value, [(1, 0)]*4)
            rotated = laws(edge, value, scan.PHASE)
            self.assertEqual(scan.recover(blank, rotated), {
                e: value if e == edge else (0, 0) for e in combinations(range(4), 2)})

    def test_wins_miss_the_difference(self):
        # Opposite real coherences in the two mask-one pairs.
        for phases in ([(1, 0)]*4, scan.PHASE):
            left = laws((0, 1), (1, 0), phases)
            right = laws((2, 3), (1, 0), phases)
            self.assertNotEqual(scan.projections(left), scan.projections(right))
            for j in range(3):
                def wins(law):
                    return sum(p for (a, b), p in law.items() if a[j] == b[1])
                self.assertEqual(wins(left[j]), wins(right[j]))

    def test_complete_copy_and_surviving_pairs(self):
        for phases in ([(1, 0)]*4, scan.PHASE):
            for row, col in product(range(3), repeat=2):
                def win_delta(x, y):
                    return sum(p[x][y]*q[x][y] for a, p in game.ROWS[row].items()
                               for b, q in game.COLS[col].items() if a[col] == b[row])
                # Coherences +1 and -1 have identical phase multipliers.
                self.assertEqual(win_delta(0, 1), win_delta(2, 3))
                a, b = phases[1]
                c, d = phases[2]
                e, f = phases[3]
                self.assertEqual((a, b), (c*e+d*f, c*f-d*e))
            baseline = laws((0, 1), (0, 0), phases)
            pos = laws((0, 1), (1, 0), phases)
            neg = laws((2, 3), (-1, 0), phases)
            combined = [{k: p[k]+n[k]-u[k] for k in u}
                        for p, n, u in zip(pos, neg, baseline, strict=True)]
            self.assertNotEqual(scan.projections(combined), scan.projections(baseline))
