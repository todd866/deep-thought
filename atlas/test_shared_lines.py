"""Exact checks for mod-11 line partitions, Paley H, and integer bounds."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

P = 11


def legendre(a):
    r = a % P
    return 0 if r == 0 else (1 if pow(r, (P - 1) // 2, P) == 1 else -1)


class SharedLinesTest(unittest.TestCase):
    def test_line_partitions(self):
        points = {(x, y) for x in range(P) for y in range(P)}
        self.assertEqual(len(points), 121)
        partitions = []
        for s in range(8):
            lines = [
                {(x, y) for x, y in points if (y - s * x) % P == c}
                for c in range(P)
            ]
            self.assertEqual(len(lines), P)
            for line in lines:
                self.assertEqual(len(line), P)
            for a, b in combinations(lines, 2):
                self.assertFalse(a & b)
            self.assertEqual(set().union(*lines), points)
            partitions.append(lines)
        self.assertEqual(len(partitions), 8)
        for s1, s2 in combinations(range(8), 2):
            for l1 in partitions[s1]:
                for l2 in partitions[s2]:
                    self.assertEqual(len(l1 & l2), 1)

    def test_paley_matrix(self):
        squares = {(x * x) % P for x in range(1, P)}
        for a in range(P):
            self.assertEqual(legendre(a), 0 if a == 0 else (1 if a in squares else -1))
        H = [[legendre(j - i) - (i == j) for j in range(P)] for i in range(P)]
        for i in range(P):
            self.assertEqual(H[i][i], -1)
            self.assertEqual(sum(H[i]), -1)
            for j in range(P):
                self.assertIn(H[i][j], (-1, 1))
                dot = sum(H[i][k] * H[j][k] for k in range(P))
                self.assertEqual(dot, 12 * (i == j) - 1)

    def test_tensor_and_scaling(self):
        rows = [[(-1)**((i & j).bit_count()) for j in range(1, 8)] for i in range(8)]
        for i, row in enumerate(rows):
            for j, other in enumerate(rows):
                self.assertEqual(sum(x*y for x, y in zip(row, other)), 8*(i == j)-1)
        for i, col in enumerate(zip(*rows)):
            for j, other in enumerate(zip(*rows)):
                self.assertEqual(sum(x*y for x, y in zip(col, other)), 8*(i == j))
        # c = (sqrt(12)-1)/11 satisfies 11c²+2c=1 and c < 1/4.
        self.assertGreater(11*Q(1,4)**2 + 2*Q(1,4), 1)
        self.assertLess((1+Q(1,4))**2 / 12 / 8, Q(1,50))
        self.assertEqual(8*121+32, 1000)
        self.assertEqual(7*121+32+1, 880)
        t = Q(211,200)
        self.assertLess(t*t*(Q(7,8)+Q(1,50)), 1)
        saving = Q(999,1000)*t*(Q(7,8)-Q(1,50))
        self.assertGreater(saving, Q(9,10))
        self.assertLess(saving, 1)

    def test_integer_bounds(self):
        lo_num, hi_num = 7 * 25 - 4, 7 * 25 + 4
        lhs_int, rhs_int = lo_num * lo_num, 2 * 9 * 9 * hi_num
        self.assertEqual((lo_num, hi_num), (171, 179))
        self.assertEqual((lhs_int, rhs_int), (29241, 28998))
        self.assertGreater(lhs_int, rhs_int)
        lhs = (Q(7, 8) - Q(1, 50)) ** 2
        rhs = Q(9, 10) ** 2 * (Q(7, 8) + Q(1, 50))
        self.assertEqual(lhs, Q(lhs_int, 40000))
        self.assertEqual(rhs, Q(rhs_int, 40000))
        self.assertGreater(lhs, rhs)


if __name__ == "__main__":
    unittest.main()
