"""Exact packing, local perturbation, and online decoding checks."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_precision import grid, read, pad, components, separation, midpoint, shifted_law
else:
    from square_precision import grid, read, pad, components, separation, midpoint, shifted_law


class PrecisionTests(unittest.TestCase):
    def test_every_label_and_error_sign(self):
        for b in range(1,6):
            margin = F(1,2**(b+1))
            for i,x in enumerate(grid(b)):
                expected = tuple(map(int,format(i,f"0{b}b")))
                for signs in product((-1,1),repeat=b):
                    e = [s*(margin-F(1,10000)) for s in signs]
                    self.assertEqual(tuple(read(x,F(-3,16),e)),expected)

    def test_two_phase_words(self):
        words = {tuple(pad(x,(F(1,7),F(-3,16)),((0,)*4,)*2))
                 for x in product(grid(4),repeat=2)}
        self.assertEqual(words,set(product((0,1),repeat=8)))

    def test_contact(self):
        pts = list(product(grid(2),repeat=2))
        self.assertEqual(len(list(components(pts,F(1,8)-F(1,1000)))),16)
        self.assertEqual(len(list(components(pts,F(1,8)))),1)
        for x,y in product(pts,repeat=2):
            m = midpoint(x,y)
            self.assertEqual(separation(x,m),separation(x,y)/2)
            self.assertEqual(separation(y,m),separation(x,y)/2)

    def test_conditional_shift(self):
        self.assertEqual(shifted_law(0),(F(1,2),)*3)
        for power in range(2,16):
            delta = F(1,2**power)
            a,b,c = shifted_law(delta)
            self.assertEqual(b-a,2*delta)
            self.assertEqual(c,F(1,2))
