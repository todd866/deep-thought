"""Check orbit averages independently of the upper certificate."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_three as game
else:
    import square_three as game


def frequencies(tree, l, r):
    mass = [F(1+z, 4) for z in (l, -l, r, -r)]
    out = [F(0)]*6

    def visit(nodes, weight):
        if not nodes:
            return
        group = nodes[0]
        idx = group[0] if len(group) == 1 else 4+sum(group)%2
        out[idx] += weight
        p = sum(mass[j] for j in group)
        cut = 1+len(nodes)//2
        visit(nodes[1:cut], weight*p)
        visit(nodes[cut:], weight*(1-p))

    for i, j, k in product(range(2), repeat=3):
        perm = [e ^ (i if e < 2 else j) ^ (2*k) for e in range(4)]
        visit([tuple(perm[e] for e in game.TESTS[int(d)]) for d in tree], F(1, 24))
    return out


class ThreeTests(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(game.optimum()[0], (36, -2))
        self.assertTrue(game.nonnegative((-F(401, 1000), 1)))
        self.assertTrue(game.nonnegative((F(402, 1000), -1)))

    def test_degree_two_frequency_identities(self):
        for l, r in product(map(F, (-1, 0, 1)), repeat=2):
            signs = (l, -l, r, -r)
            self.assertEqual(frequencies(game.PROBE, l, r),
                             [(14+z*z-9*z)/96 for z in signs] +
                             [(20-z*z)/96 for z in (l+r, l-r)])
            self.assertEqual(frequencies(game.SWITCH, l, r),
                             [(12-5*z)/48 for z in signs]+[0, 0])

    def test_both_trees_tie(self):
        def evaluate(tree, history=()):
            a, b = game.reward(history, int(tree[0]))
            if len(tree) > 1:
                cut = 1+len(tree)//2
                for hit, branch in ((True, tree[1:cut]), (False, tree[cut:])):
                    c, d = evaluate(branch, history+((int(tree[0]), hit),))
                    a, b = a+c, b+d
            return a, b
        for tree in (game.PROBE, game.SWITCH):
            self.assertEqual(evaluate(tree), (36, -2))
