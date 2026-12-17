"""Two-copy decision rule and positive partial transpose dual certificate."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .test_square_basis import label, reduce_to
else:
    from test_square_basis import label, reduce_to

XY = [(1, 1), (1, -1), (-1, 1), (-1, -1)]


class Repeat(unittest.TestCase):
    def test_physical_probabilities(self):
        for ex, b in enumerate((F(1, 5), 0, 0)):
            for s in (0, 1):
                matrix = reduce_to(label(ex, s), 13)
                for x, y in XY:
                    # XX times YY is -ZZ.
                    bit = int(x*y == 1)
                    v = {(0, bit, bit): 1, (1, 1-bit, 1-bit): x}
                    observed = F(sum(v.get(i, 0)*v.get(j, 0)*a
                                     for (i, j), a in matrix.items()), 80)
                    self.assertEqual(observed, (1+(-1)**s*F(x, 5)-b*y)/4)

    def test_decisions_and_dual(self):
        k = [[int(i == j)-F(y*z, 2) for j, (_, z) in enumerate(XY)]
             for i, (_, y) in enumerate(XY)]
        for r in range(11):
            for t in range(11-r):
                b, c = F(r, 10), F(t, 10)
                p, q = [[(1+s*c*x-b*y)/4 for x, y in XY] for s in (1, -1)]
                diag = [b*c/2, 0, -b*c/2, 0]
                local, joint, optimum = 0, 0, 0
                bound = sum(max(0, u) for u in diag)
                for i, j in product(range(4), repeat=2):
                    left, right = p[i]*p[j], q[i]*q[j]
                    x, y = XY[i]
                    vote = x if y == 1 else XY[j][0]
                    joint += (left if vote == 1 else right)/2
                    local += (left if x == 1 else right)/2
                    optimum += max(left, right)/2
                    correction = sum(k[i][l]*k[j][l]*diag[l] for l in range(4))
                    residual = left-right-correction
                    self.assertEqual(residual, 0 if x != XY[j][0] else
                                     x*c*(1+b if i == j and y == -1 else 1-b)/4)
                    bound += max(0, residual)
                self.assertEqual(bound, c)
                self.assertEqual(local, (1+c)/2)
                self.assertEqual(joint, optimum)
                self.assertEqual(joint-local, b*c/4)
