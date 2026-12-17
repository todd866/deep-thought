"""Integer checks for pure-component constraints on the veto."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .test_square_hidden import code
    from .test_square_veto import marginal
else:
    from test_square_hidden import code
    from test_square_veto import marginal


def spin(state):
    return {tuple(1-x for x in word): (-1)**sum(word)*v for word, v in state.items()}


class Spin(unittest.TestCase):
    def test_components(self):
        for sign, a, b in product((1, -1), range(-2, 3), range(-2, 3)):
            if a == b == 0:
                continue
            p = {w[:4]: v*(a, b)[w[4]] for w, v in code(sign).items()}
            for group in (7, 11, 13, 14, 15):
                left, right = marginal(p, group), marginal(spin(p), group)
                self.assertEqual(sum(left[k]*right[k] for k in left), 0)

    def test_weight_identity(self):
        # The four odd-weight residuals sum to the full odd residual.
        for values in product((0, 1), repeat=8):
            singles, triples = values[:4], values[4:]
            residual = [sum(singles)-3*a+t-2 for a, t in zip(singles, triples)]
            self.assertEqual(sum(residual), sum(values)-8)

    def test_spectral_step(self):
        for n in range(1, 33):
            for i in range(n+1):
                for j in range(n-i+1):
                    spectrum = [F(k, n) for k in (i, j, n-i-j)]
                    bias = max(0, 2*max(spectrum)-1)
                    self.assertLessEqual(2*sum(x*x for x in spectrum), 1+bias*bias)
        self.assertEqual(F(8+2, 12+4), F(5, 8))
