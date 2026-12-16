"""Exact timing and frozen controls for the two-rotor strategy."""
from fractions import Fraction as F
from itertools import product
import unittest
from unittest.mock import patch

if __package__:
    from . import square_retune as game
else:
    import square_retune as game


class RetuneTests(unittest.TestCase):
    def test_prefix_counts(self):
        cells = [F(i,16) for i in range(16)]
        self.assertEqual([len({game.sense(x,n) for x in cells}) for n in range(1,9)],
                         [2,4,6,8,10,12,16,16])
        for x in cells:
            h = game.sense(x,8)
            self.assertEqual(game.reference(h[:6]),0 if x%F(1,2)<F(3,16) else -3)

    def test_all_words(self):
        words = {game.stream(F(i,16),F(j,16)) for i,j in product(range(16),repeat=2)}
        self.assertEqual(words,set(product((0,1),repeat=8)))

    def test_frozen_controls(self):
        original = game.reference
        for offset in (0,-3):
            def frozen(h):
                return offset if len(h)==6 else original(h)
            with patch.object(game,"reference",frozen):
                self.assertEqual(len({game.sense(F(i,16),7) for i in range(16)}),14)

    def test_errors(self):
        for i in range(16):
            x = F(2*i+1,32)
            base = game.sense(x,8)
            for signs in product((-1,1),repeat=8):
                self.assertEqual(game.sense(x,8,[F(s*999,32000) for s in signs]),base)
