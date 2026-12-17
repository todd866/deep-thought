"""Construct the encoding with integer amplitudes and a common squared norm."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .test_square_veto import marginal
    from .square_shadow import swap_margin, mixed_margin
else:
    from test_square_veto import marginal
    from square_shadow import swap_margin, mixed_margin


def code(sign):
    # A representative of each X orbit satisfying the Z constraint.
    state = {}
    for e, j, k in product(range(2), repeat=3):
        a = int(sign < 0)
        word = (a ^ j ^ k, e ^ j ^ k, j, k, e)
        state[word] = sign**(j+k)
    return state


class Hidden(unittest.TestCase):
    def test_all_cuts(self):
        p, q = code(1), code(-1)
        for s, state in [(1, p), (-1, q)]:
            for (a, b, c, d, e), v in state.items():
                self.assertEqual(state[1-a, 1-b, 1-c, d, e], s*v)
                self.assertEqual(state[1-a, 1-b, c, 1-d, e], s*v)
                self.assertEqual((-1)**(a+c+d), s)
        r = {x: 2*p.get(x, 0)+q.get(x, 0) for x in p.keys() | q.keys()}
        u = {x: p.get(x, 0)+2*q.get(x, 0) for x in r}
        self.assertEqual(sum(v*v for v in r.values()), 40)
        self.assertEqual(sum(v*v for v in u.values()), 40)
        self.assertEqual(F(sum(v*u[x] for x, v in r.items()), 40), F(4, 5))
        for state in (r, u):
            self.assertEqual(marginal(state, 16), {((0,), (0,)): 20, ((1,), (1,)): 20})
        for group in range(16):
            left, right = marginal(p, group), marginal(q, group)
            a, b = marginal(r, group), marginal(u, group)
            wins = group in (7, 11, 13, 15)
            self.assertEqual(left == right, not wins)
            self.assertEqual(sum(left[k]*right[k] for k in left) == 0, wins)
            for k in a.keys() | b.keys() | left.keys() | right.keys():
                self.assertEqual(a[k]-b[k], 3*(left[k]-right[k]))
        self.assertEqual(F(sum((a[k]-b[k])**2 for k in a.keys() | b.keys()), 3200),
                         F(9, 50))

    def test_purity_correction(self):
        rest = (0, [0]*3, [F(3, 5)]*3)
        dims = [2]*3
        # The pure model cannot account for these data.
        with self.assertRaises(ValueError):
            swap_margin(dims, F(9, 50), *rest)
        self.assertGreater(mixed_margin(dims, F(3, 5), F(9, 50), *rest), 0)
        self.assertEqual(mixed_margin(dims, F(3, 5), F(9, 25)*F(7, 8), *rest), 0)
        self.assertLess(mixed_margin(dims, F(3, 5), F(9, 25), *rest), 0)

    def test_mixed_cut_correction(self):
        # Vary the weights of orthogonal components and test all complementary cuts.
        for dim in (0, 1):
            for w in range(1, 8):
                for s in (1, -1):
                    components = [{x[:4]: v for x, v in code(s).items() if x[4] == e}
                                  for e in (0, 1)]
                    if dim:
                        components[1] = {x: v*(-1)**x[2] for x, v in components[1].items()}
                    purities = []
                    for group in range(16):
                        a, b = [marginal(state, group) for state in components]
                        purities.append(F(sum((w*a[k] + (8-w)*b[k])**2
                                              for k in a.keys() | b.keys()), 32**2))
                    self.assertEqual(purities[15], F(w*w+(8-w)**2, 64))
                    for g in range(16):
                        self.assertLessEqual(abs(purities[g]-purities[15 ^ g]), 1-purities[15])
