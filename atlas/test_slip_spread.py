"""Exact linear solves for mixtures of uniform and ring coupling."""
from fractions import Fraction as F
from unittest import TestCase


def solve(n, ring, pin):
    def weight(i, j):
        if i == j:
            return F(0)
        return (1-ring)/(n-1) + (ring/2 if (i-j) % n in (1, n-1) else 0)
    mat = [[(1+pin if i == j else -weight(i, j)) for j in range(1, n)]
           + [weight(i, 0)/2] for i in range(1, n)]
    for k in range(n-1):
        row = [x/mat[k][k] for x in mat[k]]
        mat[k] = row
        for j in range(n-1):
            if j != k and mat[j][k]:
                mat[j] = [x-mat[j][k]*y for x, y in zip(mat[j], row)]
    h = [F(1, 2)] + [line[-1] for line in mat]
    for i in range(1, n):
        assert (1+pin)*h[i] == sum(weight(i, j)*h[j] for j in range(n))
    return sum(weight(0, j)**2 for j in range(n)), sum(h[1:]), sum(x*x for x in h[1:])


class Spread(TestCase):
    def test_transfer(self):
        for n in (4, 8, 16):
            for ring in (F(0), F(1, 4), F(3, 4), F(1)):
                for pin in (F(1, 10), F(1), F(10)):
                    q, total, power = solve(n, ring, pin)
                    self.assertLessEqual(4*pin**2*power, q)
                    self.assertLessEqual(q, 4*(1+pin)**2*power)
                    self.assertLessEqual(q*(total/(1+2*total))**2, power)
                    self.assertLessEqual(total**2, (n-1)*power)
                    self.assertEqual(total**2 == (n-1)*power, ring == 0)

    def test_optimum(self):
        for n in (4, 8, 16):
            c = F(1, 4)
            q, total, power = solve(n, F(0), 1/(2*c)-F(1, n-1))
            self.assertEqual((q, total, power), (F(1, n-1), c, c*c/(n-1)))
