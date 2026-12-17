from itertools import product
from fractions import Fraction as F
from unittest import TestCase

from models.square_access import adjacency, best_product, compile_product
from models.square_conjugate import pauli_masks, visible
from models.test_square_conjugate import partitions


class AccessTest(TestCase):
    def test_compiler(self):
        for n in range(1, 5):
            for a, b in product(partitions(n), repeat=2):
                edges = list(zip(a, b))
                possible = set(pauli_masks(edges))
                for mask in range(1, 1 << n):
                    plan = compile_product(edges, mask)
                    self.assertEqual(plan is not None, mask in possible)
                    if plan is None:
                        continue
                    for j, cell in enumerate(zip(*plan)):
                        self.assertIn(''.join(cell), ('XY', 'YX') if mask >> j & 1 else ('II',))
                    for blocks, word in zip((a, b), plan):
                        for block in set(blocks):
                            self.assertEqual(sum(x == block and letter == 'Y'
                                                 for x, letter in zip(blocks, word)) % 2, 0)

    def test_order(self):
        for n in range(1, 5):
            profiles = {}
            for a, b in product(partitions(n), repeat=2):
                edges = list(zip(a, b))
                graph = adjacency(edges)
                masks = {m for m in range(1 << n) if visible(edges, m)}
                self.assertEqual(profiles.setdefault(graph, masks), masks)
            for g, h in product(profiles, repeat=2):
                self.assertEqual(g <= h, profiles[g] <= profiles[h])

    def test_only_four_body_signal(self):
        edges = [(0, 0), (0, 1), (1, 2), (1, 3)]
        # Product parity fixed to -1, every proper nonempty moment zero.
        signs = [s for s in product((-1, 1), repeat=4) if s[0]*s[1]*s[2]*s[3] == -1]
        moments = {m: F(sum((-1)**sum(x < 0 for j, x in enumerate(s) if m >> j & 1)
                            for s in signs), len(signs)) for m in range(16)}
        self.assertEqual({k:v for k,v in moments.items() if v}, {0:1, 15:-1})
        self.assertEqual(best_product(edges, moments), (15, -1, ('YYYY', 'XXXX')))
        self.assertEqual(best_product([(j, j) for j in range(4)], moments), (0, 0, None))

    def test_conditional_rotation(self):
        # Real unnormalized target M = 4 IZ + 3 YY on block one with
        # the sign of YY supplied by measuring YY on the other block.
        def yy(x):
            return x ^ 3, 1 if x in (1, 2) else -1

        for x, y in product(range(4), repeat=2):
            z = (-1)**(x & 1)
            u, a = yy(x)
            v, b = yy(y)
            actual = {}
            for r in (-1, 1):
                for i, p in ((x, 4*z), (u, 3*r*a)):
                    for j, q in ((y, 1), (v, r*b)):
                        actual[i, j] = actual.get((i, j), 0) + F(p*q, 2)
            self.assertEqual({k:w for k,w in actual.items() if w},
                             {(x, y):4*z, (u, v):3*a*b})

    def test_simultaneous_bound(self):
        # The spectator's outcome can be biased and the final sign arbitrary.
        # All two-point laws on this mesh having mean zero are included.
        for u in range(1, 6):
            for v in range(1, 6):
                for z, q in product(range(-5, 6), repeat=2):
                    score = (v*abs(5*z-u*q) + u*abs(5*z+v*q))
                    self.assertLessEqual(score, 5*(u+v)*max(abs(z), abs(q)))
