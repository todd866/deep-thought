"""Independent checks of the discrete reduction and the six-edge bound."""
from itertools import product
from math import cos, sin, pi, sqrt
from random import Random
import unittest

if __package__:
    from . import square_menus as game
else:
    import square_menus as game


class MenuTests(unittest.TestCase):
    def test_all_legal_pairs(self):
        for columns in (False, True):
            tables = set(game.tables(columns))
            self.assertEqual(len(tables), 1000)
            for word, mask in tables:
                for i in range(3):
                    line = [j*3+i if columns else i*3+j for j in range(3)]
                    for reply in (word, word ^ mask):
                        self.assertEqual(sum((reply >> j) & 1 for j in line) % 2, columns)
        self.assertEqual(game.census(), {"constant conflict": 821704, "unmatched": 178176,
                                         "cycle 4": 72, "cycle 6": 48})

    def test_connected_and_frustrated(self):
        # For every common mask with no fixed conflict, explicitly
        # solve for vertex sign switches leaving just one negative edge.
        by_mask = {}
        for word, m in game.tables(True):
            by_mask.setdefault(m, []).append(word)
        count = 0
        for a, m in game.tables(False):
            for b in by_mask.get(m, []):
                if (a ^ b) & ~m:
                    continue
                edges = [(k // 3, 3 + k % 3, ((a ^ b) >> k) & 1)
                         for k in range(9) if (m >> k) & 1]
                self.assertIn(len(edges), (4, 6))
                verts = [v for i, j, _ in edges for v in (i, j)]
                self.assertTrue(all(verts.count(v) == 2 for v in set(verts)))
                for last in range(len(edges)):
                    self.assertTrue(any(all((s[i] ^ s[j] ^ sign) == (k == last)
                                            for k, (i, j, sign) in enumerate(edges))
                                        for s in product(range(2), repeat=6)))
                count += 1
        self.assertEqual(count, 120)

    def test_residual(self):
        def add(x, y, t=1):
            return tuple(a + t*b for a, b in zip(x, y))

        def dot(x, y):
            return sum(a*b for a, b in zip(x, y))

        def norm2(x):
            return dot(x, x)

        def check(x, a, y, b, z, c):
            pairs = ((add(x,y), a), (add(y,z), b), (add(z,x,-1), c))
            value = sum(dot(u,v) for u,v in pairs)
            residual = norm2(add(add(x,y,-1),z)) + sum(
                norm2(add(u,v,-sqrt(3))) for u,v in pairs)
            self.assertAlmostEqual(residual, 2*sqrt(3)*(3*sqrt(3)-value))
            return (12 + value)/18

        self.assertAlmostEqual(check(*[(cos(k*pi/6), sin(k*pi/6)) for k in range(6)]),
                               2/3 + sqrt(3)/6)
        rng = Random(714)
        for _ in range(100):
            directions = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(6)]
            self.assertLess(check(*(tuple(t/sqrt(norm2(v)) for t in v)
                                    for v in directions)), 2/3 + sqrt(3)/6)
