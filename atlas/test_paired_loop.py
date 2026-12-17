"""Independent six-coordinate recurrence for the signed loop example."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import unittest


def matrix(r):
    def entry(i, j):
        if i//2 == j//2:
            return -3 if i == j else 0
        weight = r if {i//2, j//2} == {0, 2} else 1
        return Q(1, 4) + (-1)**(i+j)*weight*Q(1, 2)
    return [[entry(i, j) for j in range(6)] for i in range(6)]


def derivatives(r, a, b):
    K = matrix(r)
    q = [[0, 0, 0, 0, a, b], [0]*6]
    for _ in range(5):
        q.append([sum(x*y for x, y in zip(row, q[-2])) for row in K])
    return q


class PairedLoop(unittest.TestCase):
    def test_signal(self):
        for r, a, b in product([Q(-1), Q(-2, 3), Q(0), Q(1)], repeat=3):
            q = derivatives(r, a, b)
            def total(n):
                return sum(comb(n, j)*q[j][i]*q[n-j][i]
                           for i in range(2) for j in range(n+1))
            self.assertEqual((total(6)+30*total(4))/30,
                             (a+b)**2/16 + r*(a-b)**2/2)
            if a == b:
                self.assertEqual(q, derivatives(1, a, b))

    def test_no_missing_cross_layer_edges(self):
        for r in (-1, 1):
            K = matrix(r)
            for i, row in enumerate(K):
                self.assertEqual(sum(map(abs, row)), 5)
                for j, value in enumerate(row):
                    self.assertEqual(value, K[j][i])
                    if i//2 != j//2:
                        self.assertNotEqual(value, 0)
