"""Exact checks for clock-dependent copies and the two-laboratory bound."""
from fractions import Fraction as F
from itertools import permutations
import unittest

if __package__:
    from .test_square_repeat import XY
    from .test_square_basis import ORDER, reduce_to, label
else:
    from test_square_repeat import XY
    from test_square_basis import ORDER, reduce_to, label


class Timing(unittest.TestCase):
    def check_law(self, c, u, v):
        k = [[int(i == j)-F(y*z, 2) for j, (_, z) in enumerate(XY)]
             for i, (_, y) in enumerate(XY)]
        a, b = max(u, v), min(u, v)
        h = ((c-a, c-b), (c-a, c+b))
        jblock = ((a+b, 0), (a-b, 0))
        def table(block, i, j):
            if v > u:
                i, j = j, i
            if i//2 != j//2:
                return F(0)
            return (-1)**(i//2)*block[i%2][j%2]/F(4)
        first = second = best = bound = F(0)
        for i, (x, y) in enumerate(XY):
            for j, (w, z) in enumerate(XY):
                diff = (c*(x+w)-u*x*z-v*y*w)/8
                first += diff*(x if y == 1 else w)/4
                second += diff*(w if z == 1 else x)/4
                best += abs(diff)/4
                correction = sum(k[i][l]*table(jblock, l, m)*k[j][m]
                                 for l in range(4) for m in range(4))
                self.assertEqual(diff, table(h, i, j)+correction)
                bound += max(0, table(h, i, j))+max(0, table(jblock, i, j))
        self.assertEqual(bound, c)
        self.assertEqual(first, c/2+v/4)
        self.assertEqual(second, c/2+u/4)
        self.assertEqual(best, max(first, second))
        return first+F(1, 2), second+F(1, 2)

    def test_grid(self):
        for c in range(6):
            for u in range(c+1):
                for v in range(c+1):
                    self.check_law(F(c, 5), F(u, 5), F(v, 5))

    def test_clock(self):
        rows = {'V': (0, 10, 0, 10), 'F': (0, 10, 0, -10),
                'O': (F(10, 3), 0, F(5, 3), 0)}
        seen = []
        for order in set(permutations('VFOOO')):
            self.assertEqual([sum(rows[w][i] for w in order)/F(5) for i in range(4)],
                             [2, 4, 1, 0])
            path = list(zip(order, order[1:]+order[:1]))
            u = F(path.count(('V', 'F')), 5)
            v = F(path.count(('F', 'V')), 5)
            seen.append(self.check_law(F(1, 5), u, v))
        low, high = F(3, 5), F(13, 20)
        self.assertEqual(seen.count((low, high)), 5)
        self.assertEqual(seen.count((high, low)), 5)
        self.assertEqual(seen.count((low, low)), 10)
        self.assertEqual(self.check_law(F(1, 5), F(1, 25), F(1, 25)), (F(61, 100),)*2)

    def test_four_qubit_lift(self):
        for s in (0, 1):
            matrices = []
            for a, x, y, z, c, b in [(0, 10, 0, 10, 1, 0), (0, 10, 0, -10, 0, 1),
                                      (F(10, 3), 0, F(5, 3), 0, 0, 0)]:
                rows = [[10, a, x, y], [a, 10, y, z], [x, y, 10, a], [y, z, a, 10]]
                def word(i):
                    return ORDER[i] + ((i//2) ^ s,)*2
                state = {(word(i), word(j)): rows[i][j]*(-1)**(s*((i//2) ^ (j//2)))
                         for i in range(4) for j in range(4)}
                matrices.append(state)
                def flip(v):
                    return (1-v[0], 1-v[1], *v[2:])
                dephased = {(i, j): (val+state[flip(i), flip(j)])/F(2)
                            for (i, j), val in state.items()}
                for rho, strength in [(state, b), (dephased, 0)]:
                    reduced = reduce_to(rho, 13)
                    for vote, flag in XY:
                        d = int(vote*flag == 1)
                        ket = {(0, d, d): 1, (1, 1-d, 1-d): vote}
                        prob = sum(ket.get(i, 0)*ket.get(j, 0)*val
                                   for (i, j), val in reduced.items())/F(80)
                        self.assertEqual(prob, F(1+(-1)**s*c*vote-strength*flag, 4))
            target = label(0, s)
            for key, val in target.items():
                self.assertEqual(sum(w*m[key] for w, m in zip((1, 1, 3), matrices)), 5*val)
