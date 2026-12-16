"""Stress the rounding argument with four rank-one effects per line.

The Bell transpose has already been absorbed into Alice's coordinates.
All four directions have unit length. The dominant and rare pairs have
opposite weighted heights and span perpendicular horizontal directions.
"""
from itertools import product
from math import cos, sin, sqrt, pi, prod
import unittest

if __package__:
    from .square_recover import cycle_replies
else:
    from square_recover import cycle_replies


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def line(k, rare):
    i, side = divmod(k, 2)
    words = [cycle_replies(i, i, a, a)[side] for a in (0, 1)]
    fixed = next(j for j in range(3) if words[0][j] == words[1][j])
    effects = []
    for g, weight in enumerate((1-rare, rare)):
        angle = k*pi/6 + g*pi/2
        height = -0.6 if g else 0.6*rare/(1-rare)
        for bit, word in enumerate(words):
            # Unequal weights exercise nonzero scalar correlations.
            # Set the two heights so the horizontal components cancel.
            skew = (-1)**bit * height**2 / 3
            z = (height**2 + skew) / (height*(1+skew))
            length = (-1)**bit * sqrt(1-z**2)
            n = (length*cos(angle), length*sin(angle), z)
            signs = tuple((-1)**(v ^ (g and j != (fixed+1) % 3))
                          for j, v in enumerate(word))
            effects.append((signs, weight*(1+skew)/2, n, g))
    return fixed, effects


def observable(effects, j, group=None):
    parts = [(s[j], p, n) for s, p, n, g in effects if group is None or group == g]
    weight = sum(p for _, p, _ in parts)
    return tuple(sum(sign*p*x[k] for sign, p, x in parts) / weight for k in range(3))


CORRELATION_LIMIT = 3 + 3*sqrt(3)


class BudgetTests(unittest.TestCase):
    def test_projective_calibration(self):
        # Compute the correlation from the legal signs and Bell law.
        total = 0
        for i, j in product(range(3), repeat=2):
            corr = cos((2*i - 2*j - 1)*pi/6)
            for a, b in product(range(2), repeat=2):
                row, col = cycle_replies(i, j, a, b)
                p = (1 + (-1)**(a+b)*corr)/4
                total += (-1)**(row[j]+col[i])*p
        self.assertAlmostEqual(total, CORRELATION_LIMIT)
        self.assertAlmostEqual((9 + total)/18, 2/3 + sqrt(3)/6)
        self.assertTrue(8.19 < CORRELATION_LIMIT < 9)

    def test_rounding(self):
        for strength in (0.00001, 0.0001, 0.001, 0.01, 0.08, 0.2):
            rare = [strength*(k+1)/6 for k in range(6)]
            lines = [line(k, r) for k, r in enumerate(rare)]
            for k, (_, effects) in enumerate(lines):
                self.assertEqual(len({s for s, *_ in effects}), 4)
                self.assertAlmostEqual(sum(p for _, p, *_ in effects), 1)
                for s, p, n, _ in effects:
                    self.assertEqual(prod(s), (-1)**(k % 2))
                    self.assertAlmostEqual(dot(n, n), 1)
                    self.assertTrue(0 < p < 0.5)
                for j in range(3):
                    self.assertAlmostEqual(sum(p*n[j] for _, p, n, _ in effects), 0)
            total = fixed_loss = leakage = vectors = 0
            edges = []
            for i, j in product(range(3), repeat=2):
                f, a = lines[2*i]
                h, b = lines[2*j+1]
                self.assertEqual(f == j, h == i)
                law = [(s[j]*t[i], p*q*(1+dot(u,v)))
                       for s,p,u,_ in a for t,q,v,_ in b]
                self.assertAlmostEqual(sum(p for _, p in law), 1)
                corr = sum(sign*p for sign,p in law)
                total += corr
                if j == f:
                    fixed_loss += 1-corr
                else:
                    edges.append((i,j))
                    vectors += dot(observable(a,j), observable(b,i))
                    leakage += abs(sum(s[j]*p for s,p,*_ in a) *
                                   sum(t[i]*q for t,q,*_ in b))
            averaged = 0
            limit = CORRELATION_LIMIT
            for g in product((0, 1), repeat=6):
                weight = prod(r if bit else 1-r for bit,r in zip(g, rare))
                value = sum(dot(observable(lines[2*i][1], j, g[2*i]),
                                observable(lines[2*j+1][1], i, g[2*j+1]))
                            for i,j in edges)
                if not any(g):
                    self.assertLessEqual(3+value, limit+1e-12)
                averaged += value*weight
            self.assertGreater(leakage, 0)
            self.assertAlmostEqual(vectors, averaged)
            self.assertLessEqual(total, 3+averaged+leakage-fixed_loss+1e-12)
            d = 2*sum(rare)
            self.assertLessEqual(3+averaged, limit+0.405*d)
            if strength <= 0.0001:
                self.assertGreater(total, 8.19)
            if total > 8.19:
                self.assertGreaterEqual(fixed_loss-leakage, 0.41*d)
                self.assertLessEqual(total, limit-0.005*d)
